import Qwe.FiniteNormalize
import Qwe.FinitePrefix

/-! Normalized integer representatives of irreducible two-row states
with two negative heads. This supplies the hypotheses for the finite
tests, starting with an arbitrary pair including its gap labels. -/
namespace Qwe.Rauzy

namespace Finite
variable {s t : State} {p : Local.Row}

theorem perm_subset {u v : List Nat} (nd : u.Nodup) (sub : u ⊆ v)
    (le : u.length = v.length) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp le.symm
    exact .nil
  | cons a u ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    apply List.Perm.trans _ List.perm_middle.symm
    apply List.Perm.cons
    apply ih rest
    · intro x m
      have ne : x ≠ a := fun e => fresh (e ▸ m)
      have hit := sub (List.mem_cons_of_mem _ m)
      simp [ne] at hit
      exact List.mem_append.mpr hit
    · simp at le ⊢
      omega

theorem test_irred (v : Valid (state p)) (ir : Irred (state p)) :
    Local.irreducible p = true := by
  have ok := v
  simp only [Valid,state,pair,row_names,indices_top] at ok
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp hi
  have lt : i+1 < p.length := by omega
  apply List.any_eq_true.mpr
  apply Classical.byContradiction
  intro no
  apply ir (i+1) (by omega) (by rw [size]; exact lt)
  simp only [state,pair,row_names,indices_top,←List.map_take,Local.indices,List.take_range,
    Nat.min_eq_left (Nat.le_of_lt lt)]
  apply List.Perm.symm
  apply perm_subset
  · rw [List.map_take]
    exact List.Pairwise.take (ok.2.nodup ok.1)
  · intro a hit
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨j,_,e⟩ := List.mem_map.mp (ok.2.mem_iff.mpr
      (List.mem_map_of_mem (List.mem_of_mem_take m)))
    have small : ¬ i+1 < x.natAbs := fun h => no ⟨x,m,decide_eq_true h⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),e⟩
  · simp [Nat.min_eq_left (Nat.le_of_lt lt)]

private theorem blank_neg (s : State) : BothNegative (blank s) ↔ BothNegative s := by
  have eq (r : Row) : signAt (r.map blankCell) = signAt r := by
    funext i
    induction r with
    | nil => rfl
    | cons x r ih => simp [signAt_cons,ih,blankCell]
  simp only [BothNegative,Negative.negative,forget,strip,blank,eq]
  simp [names,List.map_map,Function.comp_def,blankCell]

private theorem paint_neg (v : Valid s) (d : Distinct s) (neg : BothNegative s)
    {f : Nat → Nat} (inj : ∀ i j, f i = f j → i = j) (b : Nat → Bool) :
    BothNegative (rename f b s) := by
  have sign (u : Row) (nd : (names u).Nodup) (i : Nat) (hit : i ∈ names u) :
      signAt (u.map (paint f b)) (f i) = (signAt u i != b i) := by
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hit
    have nd' : (names (u.map (paint f b))).Nodup := by
      rw [names_paint]
      exact List.Pairwise.map f (fun _ _ e h => e (inj _ _ h)) nd
    rw [signAt_mem nd m]
    exact signAt_mem nd' (List.mem_map_of_mem m)
  have same (i : Nat) (hit : i ∈ names s.1) :
      Negative.negative (forget (rename f b s)) (f i) = Negative.negative (forget s) i := by
    simp only [Negative.negative,forget,strip,rename,
      sign _ v.1 i hit,sign _ (v.2.nodup v.1) i (v.2.mem_iff.mp hit)]
    cases signAt s.1 i <;> cases signAt s.2 i <;> cases b i <;> rfl
  obtain ⟨x,y,u,w,top,bot,_⟩ := d
  change names s.1 = x::u at top
  change names s.2 = y::w at bot
  have a := same x (by rw [top]; exact List.mem_cons_self)
  have z := same y (v.2.mem_iff.mpr (by rw [bot]; exact List.mem_cons_self))
  unfold BothNegative at *
  simp only [rename,names_paint,top,bot,List.map_cons,List.headD_cons] at neg a z ⊢
  exact ⟨a.trans neg.1,z.trans neg.2⟩

end Finite

theorem Bare.bothNegative {s t : State} (h : Bare s t) (v : Valid s)
    (d : Distinct s) (neg : BothNegative s) : BothNegative t := by
  obtain ⟨f,b,inj,_,eq⟩ := h
  apply (Finite.blank_neg t).mp
  rw [←eq]
  exact Finite.paint_neg ((blank_valid _).mpr v) ((blank_distinct _).mpr d)
    ((Finite.blank_neg s).mpr neg) inj b

namespace Finite
variable {s t : State} {p : Local.Row}

private theorem fresh (u : List Nat) : ∃ j, ∀ i ∈ u, i < j := by
  induction u with
  | nil => exact ⟨1,by simp⟩
  | cons i u ih =>
    obtain ⟨j,all⟩ := ih
    refine ⟨max (i+1) j,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | hit
    · omega
    · have := all x hit
      omega

/-- The finite checker reserves zero. Swap that possible name with
one strictly beyond the two rows before assigning integer signs. -/
theorem represent (v : Valid s) : ∃ p : Local.Row, Bare s (state p) := by
  obtain ⟨j,lt⟩ := fresh (names s.1)
  let f := fun n : Nat => if n = 0 then j else if n = j then 0 else n
  have inv (n : Nat) : f (f n) = n := by
    unfold f
    split <;> split <;> (try split) <;> (try split) <;> omega
  have pos (n : Nat) (mem : n ∈ names s.1) : 0 < f n := by
    have := lt _ mem
    unfold f
    split <;> (try split) <;> omega
  let encode := fun c : Cell => if c.sign then -(f c.name : Int) else (f c.name : Int)
  have row (r : Row) (sub : names r ⊆ names s.1) :
      (r.map blankCell).map (paint f (fun _ => false)) = (r.map encode).map cell := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro c m
    have := pos c.name (sub (List.mem_map_of_mem m))
    cases sign : c.sign <;>
      simp [paint,blankCell,encode,sign,cell,show ¬ (f c.name : Int) < 0 by omega,
        this]
  have equiv : Equivalent (blank s) (pair (s.1.map encode) (s.2.map encode)) := by
    exact ⟨f,fun _ => false,fun i k e => (inv i).symm.trans ((congrArg f e).trans (inv k)),
      fun k => ⟨f k,inv k⟩,Prod.ext (row _ (List.Subset.refl _))
        (row _ (fun _ m => v.2.mem_iff.mpr m))⟩
  have nz : ∀ x ∈ s.1.map encode, x ≠ 0 := by
    intro x m
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp m
    have := pos c.name (List.mem_map_of_mem hit)
    unfold encode
    split <;> omega
  have eq := norm (equiv.valid ((blank_valid _).mpr v)) nz
  refine ⟨Local.normalize (s.1.map encode) (s.2.map encode),?_⟩
  unfold Bare
  rw [blank_state]
  exact equiv.trans eq

private theorem signs (v : Valid (state p)) (neg : BothNegative (state p)) :
    p.headD 0 < 0 ∧ (∀ x ∈ p, x.natAbs = 1 → x < 0) := by
  have upper (u : List Nat) (i : Nat) :
      signAt ((u.map Int.ofNat).map cell) i = false := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.map_cons,List.map_cons,signAt_cons,ih]
      simp [cell,show ¬ (x : Int) < 0 by omega]
  have bot : (names (p.map cell)).Nodup := v.2.nodup v.1
  simp only [BothNegative,Negative.negative,forget,strip,state,pair,row_names,indices_top] at neg
  simp only [Local.top,upper] at neg
  cases p with
  | nil => simp [Local.indices,signAt] at neg
  | cons a p =>
    have one : (Local.indices ((a::p).length)).headD 0 = 1 := by
      simp [Local.indices,List.range_succ_eq_map]
    rw [one,show ((a::p).map Int.natAbs).headD 0 = a.natAbs from rfl] at neg
    have read (x : Int) (h : x ∈ a::p) : signAt ((a::p).map cell) x.natAbs = decide (x < 0) :=
      signAt_mem bot (List.mem_map_of_mem h)
    constructor
    · have lower := neg.2
      rw [read a List.mem_cons_self] at lower
      simpa using lower
    · intro x hit name
      have lower := neg.1
      rw [←name,read x hit] at lower
      simpa using lower

theorem check_input {s : State} {p : Local.Row} (v : Proper s) (neg : BothNegative s)
    (e : Bare (state p) s) :
    (p.map Int.natAbs).Perm (Local.indices s.1.length) ∧ p.headD 0 < 0 ∧
    (∀ x ∈ p, x.natAbs = 1 → x < 0) ∧ Local.irreducible p = true := by
  have b : Bare s (state p) := Equivalent.symm e
  have valid := b.valid v.1
  have len : s.1.length = p.length := by
    have h := Equivalent.length b
    simp only [blank_state,size] at h
    simpa [blank] using h
  obtain ⟨head,one⟩ := signs valid (b.bothNegative v.1 v.2.1 neg)
  refine ⟨?_,head,one,test_irred valid (b.irred v.2.2)⟩
  rw [len]
  simpa only [state,pair,row_names,indices_top] using valid.2.symm

theorem input {s : State} (v : Proper s) (neg : BothNegative s) :
    ∃ p : Local.Row, Bare (state p) s ∧
    (p.map Int.natAbs).Perm (Local.indices s.1.length) ∧ p.headD 0 < 0 ∧
    (∀ x ∈ p, x.natAbs = 1 → x < 0) ∧ Local.irreducible p = true := by
  obtain ⟨p,b⟩ := represent v.1
  exact ⟨p,Equivalent.symm b,check_input v neg (Equivalent.symm b)⟩

end Finite
end Qwe.Rauzy
