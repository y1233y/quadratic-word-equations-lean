import Qwe.ReturnClassify
import Qwe.ReturnJoin

/-! A separated pair in standard form forces μ ≤ 5. Pass the
one- and two-insertion tests from the signed rows to individual
matrix entries and then to the full matrix on arbitrary names. -/
namespace Qwe.Rauzy.Return
open Select Inversion
namespace Template
variable {s : State} {d : Bool} {u : List Nat} {x y : Nat}

def number (s : State) (d : Bool) (u : List Nat) (x : Nat) :=
  if x ∈ u then anchor (u.idxOf x) else label (token s d u x)

theorem Base.cap (h : Base s d u) (mx : Mem s x) : number s d u x ≤ 8 := by
  unfold number
  split
  · unfold anchor
    split <;> decide
  · exact (h.cert mx (by assumption)).bound

private theorem bit (p : Proper s) (d : Bool) (mx : Mem s x) (my : Mem s y) (ne : x ≠ y) :
    mat s x y = (decide (pos s d x < pos s d y) ^^ decide (pos s (!d) x < pos s (!d) y)) := by
  rw [Inversion.symmetric p x mx y my,mat,ite_eq_right ne.symm]
  cases d
  · rfl
  · exact Bool.xor_comm _ _

private theorem fixed_pair {x y : Nat} (hx : x ∈ anchors) (hy : y ∈ anchors) :
    entry (anchor x) (anchor y) = if x = y then fixed x else true :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp anchors_checked x hx) y hy)

theorem Base.fixed_pair (h : Base s d u) (hx : x ∈ u) (hy : y ∈ u) :
    mat s x y = entry (anchor (u.idxOf x)) (anchor (u.idxOf y)) := by
  rw [Template.fixed_pair (h.idx hx) (h.idx hy)]
  by_cases eq : x = y
  · subst y; simp [mat,h.sign _ hx]
  have neq := idx_ne hx hy eq
  have mx := h.top.2.1 _ hx
  have my := h.top.2.1 _ hy
  rw [ite_eq_right neq,bit h.std.ok d mx my eq]
  have key (i j : Nat) (hi : i ∈ u) (hj : j ∈ u) (lt : u.idxOf i < u.idxOf j) :
      pos s d i < pos s d j ∧ pos s (!d) j < pos s (!d) i := by
    have dir : u.Pairwise (fun i j => pos s (!d) j < pos s (!d) i) :=
      List.pairwise_reverse.mp h.bot.1
    have l := List.idxOf_lt_length_of_mem hi
    have r := List.idxOf_lt_length_of_mem hj
    exact ⟨by simpa only [List.getElem_idxOf] using
        List.pairwise_iff_getElem.mp h.top.1 _ _ l r lt,
      by simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp dir _ _ l r lt⟩
  rcases Nat.lt_or_gt_of_ne neq with lt|lt
  · obtain ⟨a,b⟩ := key x y hx hy lt
    simp [a,Nat.not_lt_of_ge (Nat.le_of_lt b)]
  · obtain ⟨a,b⟩ := key y x hy hx lt
    simp [b,Nat.not_lt_of_ge (Nat.le_of_lt a)]

theorem Base.mixed_pair (h : Base s d u) (hx : x ∈ u) (my : Mem s y) (hy : y ∉ u) :
    mat s x y = entry (anchor (u.idxOf x)) (label (token s d u y)) := by
  have prob := (h.cert my hy).edge _ (h.idx hx)
  have left := (sorted_position h.std.ok h.top my hy).2 x hx
  have right := (sorted_position h.std.ok h.bot my (by simpa)).2 x (by simpa)
  rw [h.rev_idx hx] at right
  rw [bit h.std.ok d (h.top.2.1 x hx) my (fun eq => hy (eq ▸ hx))]
  simp only [left,right]
  exact prob

theorem Base.model (h : Base s d u) : Represents s (number s d u) := by
  refine ⟨fun _ => h.cap,?_,?_⟩
  · obtain ⟨w,eq⟩ := List.head?_eq_some_iff.mp h.top.2.2
    refine ⟨_,head_mem h.std.ok d,?_⟩
    rw [number,ite_eq_left (by rw [eq]; simp),eq,List.idxOf_cons_self]
    decide
  intro x mx y my nz
  by_cases hx : x ∈ u
  · by_cases hy : y ∈ u
    · rw [number,number,ite_eq_left hx,ite_eq_left hy]
      exact h.fixed_pair hx hy
    · rw [number,number,ite_eq_left hx,ite_eq_right hy]
      exact h.mixed_pair hx my hy
  by_cases hy : y ∈ u
  · rw [Inversion.symmetric h.std.ok x mx y my,
      Template.symmetric _ _ (h.cap mx) (h.cap my),number,number,ite_eq_left hy,ite_eq_right hx]
    exact h.mixed_pair hy mx hx
  rw [number,number,ite_eq_right hx,ite_eq_right hy] at nz ⊢
  by_cases same : x = y
  · subst y
    rw [mat,ite_eq_left rfl,←(h.cert mx hx).diag]
    simp [token]
  rw [bit h.std.ok d mx my same]
  exact h.pair mx hx my hy same nz

theorem base_of_separated (std : Standard s) (clean : Clean s) (sep : Separated s) :
    ∃ d u, Base s d u := by
  obtain ⟨d,i,j,z,mi,mj,az,a,b,c,e,f,g,h,l⟩ := sep
  obtain ⟨mz,pz⟩ := az.positive std.ok.1
  change Mem s z at mz
  have p := std.ok
  have mem : ∀ w ∈ [head s d,i,z,j,head s (!d)], Mem s w := by
    simp [head_mem p,mi.mem,mj.mem,mz]
  have top : sorted s d [head s d,i,z,j,head s (!d)] := by
    simp [sorted,List.pairwise_cons]; omega
  have bot : sorted s (!d) [head s (!d),j,z,i,head s d] := by
    simp [sorted,List.pairwise_cons]; omega
  refine ⟨d,_,std,clean,⟨top,mem,rfl⟩,⟨bot,?_,rfl⟩,rfl,?_⟩
  · intro w hw
    exact mem w (List.mem_reverse.mp hw)
  · let u := [head s d,i,z,j,head s (!d)]
    have nd : u.Nodup := top.imp (fun {i j} lt eq => by subst j; omega)
    intro x hx
    obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp hx
    change Negative.negative (forget s) u[n] = fixed (u.idxOf u[n])
    rw [nd.idxOf_getElem]
    change n < 5 at lt
    have alt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases alt with rfl|rfl|rfl|rfl|rfl
    · exact std.sign d
    · exact mi.neg
    · exact pz
    · exact mj.neg
    · exact std.sign (!d)

end Template

theorem rank_claim : RankClaim := by
  intro s std clean sep
  obtain ⟨_,_,model⟩ := Template.base_of_separated std clean sep
  exact model.model.bound_mu std.ok

end Qwe.Rauzy.Return
