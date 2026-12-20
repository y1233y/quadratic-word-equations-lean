import Qwe.SevenCount
import Qwe.SevenSplice

/-! §9.4. Sum the half-lengths of all cycles. A four-point root
contributes only one to μ, so some other cycle has half-length ≥ 2. -/
namespace Qwe.Rauzy.Seven
open Diagram

variable {s : State} {F : Frame} {m : Place} {x y : Point}

private theorem stays (d : Displays F m s) (reg : Regular F) (P : Point → Prop)
    (top : ∀ z, P z → P (T F z)) (bot : ∀ z, P z → P (B F z))
    (path : Marked.Connected F x y) : P x ↔ P y := by
  have next (j : Bool) {u w : Point} {g : Signed.Row} (a : (u,w,g) ∈ F.row j)
      (h : P u) : P w := by
    have eq := (d.gap_perfect reg j).get (x := u) (y := w)
      (List.mem_map_of_mem (f := fun e : Arc => (e.1,e.2.1)) a)
    rw [← eq]
    cases j
    · exact top _ h
    · exact bot _ h
  induction path with
  | self => exact Iff.rfl
  | edge edge =>
    rcases List.mem_append.mp edge with a|b
    · exact ⟨next false a,next false (d.reverse (b := false) a)⟩
    · exact ⟨next true b,next true (d.reverse (b := true) b)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem parallel_component (d : Displays F m s) (reg : Regular F) (hx : x ∈ F.points)
    (eq : T F x = B F x) (path : Marked.Connected F x y) :
    y ∈ [x,T F x] := by
  have tt : T F (T F x) = x := ((d.gap_perfect reg false).closed hx).2.2
  have bb : B F (B F x) = x := ((d.gap_perfect reg true).closed hx).2.2
  apply (stays d reg (fun z => z ∈ [x,T F x]) _ _ path).mp List.mem_cons_self
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [tt]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [eq,bb]

theorem short_component (d : Displays F m s) (reg : Regular F) (hx : x ∈ F.points)
    (short : T F (B F (T F x)) = B F x) (path : Marked.Connected F x y) :
    y ∈ [x,T F x,B F x,B F (T F x)] := by
  have tm : T F x ∈ F.points := ((d.gap_perfect reg false).closed hx).1
  have bm : B F (T F x) ∈ F.points := ((d.gap_perfect reg true).closed tm).1
  have tt : T F (T F x) = x := ((d.gap_perfect reg false).closed hx).2.2
  have bb : B F (B F x) = x := ((d.gap_perfect reg true).closed hx).2.2
  have bt : B F (B F (T F x)) = T F x := ((d.gap_perfect reg true).closed tm).2.2
  have tb : T F (B F x) = B F (T F x) :=
    (congrArg (T F) short.symm).trans ((d.gap_perfect reg false).closed bm).2.2
  apply (stays d reg (fun z => z ∈ [x,T F x,B F x,B F (T F x)]) _ _ path).mp
    List.mem_cons_self
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [tt,tb,short]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [bb,bt]

namespace Forest
open Marked
open scoped Classical

private theorem even (f : Point → Point) (l : List Point) (nd : l.Nodup)
    (closed : ∀ z ∈ l, f z ∈ l ∧ f z ≠ z ∧ f (f z) = z) : l.length % 2 = 0 := by
  cases l with
  | nil => rfl
  | cons z l =>
    obtain ⟨mem,ne,back⟩ := closed z List.mem_cons_self
    have p := (List.perm_cons_erase ((List.mem_cons.mp mem).resolve_left ne)).cons z
    obtain ⟨mz,rest⟩ := List.nodup_cons.mp (p.nodup nd)
    obtain ⟨mf,good⟩ := List.nodup_cons.mp rest
    have h := even f (l.erase (f z)) good (by
      intro y hy
      obtain ⟨h,ne',back'⟩ := closed y (p.mem_iff.mpr
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      refine ⟨?_,ne',back'⟩
      rcases List.mem_cons.mp (p.mem_iff.mp h) with eq | h
      · exact False.elim (mf ((back'.symm.trans (congrArg f eq)) ▸ hy))
      rcases List.mem_cons.mp h with eq|h
      · have yz := back'.symm.trans ((congrArg f eq).trans back)
        exact False.elim (mz (List.mem_cons_of_mem _ (yz ▸ hy)))
      · exact h)
    simp only [List.length_cons]
    have len := p.length_eq
    simp only [List.length_cons] at len
    omega
termination_by l.length
decreasing_by subst_vars; have := p.length_eq; simp only [List.length_cons] at *; omega

noncomputable def half (F : Frame) (x : Point) :=
  F.points.countP (fun z => decide (Connected F x z)) / 2

theorem cycle_size (d : Displays F m s) (r : Regular F) (hx : x ∈ F.points) :
    F.points.countP (fun z => decide (Connected F x z)) = 2*half F x ∧ 1 ≤ half F x := by
  let l := F.points.filter fun z => decide (Connected F x z)
  have nd : l.Nodup := List.Pairwise.filter _ r.top
  have h := even (T F) l nd (by
    intro z m
    obtain ⟨mz,c⟩ := List.mem_filter.mp m
    obtain ⟨g,f⟩ := (d.gap_perfect r false).closed mz
    refine ⟨List.mem_filter.mpr ⟨g,decide_eq_true (.trans (of_decide_eq_true c) ?_)⟩,f⟩
    obtain ⟨⟨z,y,k⟩,arc,rfl⟩ := List.mem_map.mp mz
    change Connected F z (T F z)
    unfold T
    rw [Splice.partner_of_mem r.top arc]
    exact .edge (List.mem_append_left _ arc))
  have m : x ∈ l := List.mem_filter.mpr ⟨hx,decide_eq_true (.self _)⟩
  have pos := List.length_pos_of_mem m
  unfold half
  rw [List.countP_eq_length_filter]
  change l.length = 2*(l.length/2) ∧ 1 ≤ l.length/2
  omega

private noncomputable def weight (l : List Point) (c : Point → Prop) :=
  l.countP (fun x => decide (c x))

private theorem insert (cs : List (Point → Prop)) (nd : cs.Nodup)
    (all : cs ⊆ classes F) (x : Point) (xs : List Point) :
    (cs.map (weight (x::xs))).sum =
      (cs.map (weight xs)).sum + if Connected F x ∈ cs then 1 else 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (all List.mem_cons_self))
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      ih rest (fun _ m => all (List.mem_cons_of_mem _ m))]
    have h : weight (x::xs) (Connected F z) =
        weight xs (Connected F z) + if Connected F z x then 1 else 0 := by
      simp [weight,List.countP_cons]
    simp only [h,List.mem_cons]
    by_cases e : Connected F z x
    · have eq := (same_class _ _).mpr e
      simp [←eq,out,e]
      omega
    · have ne : Connected F x ≠ Connected F z := fun h => e ((same_class _ _).mp h.symm)
      simp [e,ne,Nat.add_assoc]

private theorem total (F : Frame) (l : List Point) (sub : l ⊆ F.points) :
    ((classes F).map (weight l)).sum = l.length := by
  induction l with
  | nil =>
    generalize classes F = cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  | cons x l ih =>
    rw [insert _ (classes_nodup F) (List.Subset.refl _) x l,
      ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
      ite_eq_left (classes_mem x (sub List.mem_cons_self)),List.length_cons]

noncomputable def contribution (F : Frame) (c : Point → Prop) := weight F.points c / 2 - 1

/-- μ = ∑ᵢ (ℓᵢ − 1), including the root cycle. -/
theorem half_sum (v : Proper s) (d : Displays F m s) (reg : Regular F) :
    mu s = ((classes F).map (contribution F)).sum := by
  have aux (cs : List (Point → Prop)) (sub : cs ⊆ classes F) :
      (cs.map (weight F.points)).sum = 2*(cs.length + (cs.map (contribution F)).sum) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (sub List.mem_cons_self))
      obtain ⟨a,b⟩ := cycle_size d reg hz
      rw [List.map_cons,List.sum_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),
        List.map_cons,List.sum_cons,List.length_cons]
      unfold contribution weight
      omega
  have h := aux (classes F) (List.Subset.refl _)
  rw [total _ _ (List.Subset.refl _),Frame.points,List.length_map,←d.top.length_eq,gaps_length] at h
  rw [mu_eq v.1 v.2.1,count_classes v d reg]
  omega

theorem short_bound (d : Displays F m s) (reg : Regular F) (hx : x ∈ F.points)
    (short : T F (B F (T F x)) = B F x) : half F x ≤ 2 := by
  have sub : (F.points.filter (fun z => decide (Connected F x z))) ⊆
      [x,T F x,B F x,B F (T F x)] := by
    intro z h
    exact short_component d reg hx short (of_decide_eq_true (List.mem_filter.mp h).2)
  have le := List.Nodup.length_le_of_subset (List.Pairwise.filter _ reg.top) sub
  unfold half
  rw [List.countP_eq_length_filter]
  simp only [List.length_cons,List.length_nil] at le
  unfold Frame.points
  omega

theorem outside_large (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (high : 6 ≤ mu s) (short : T F (B F (T F F.root)) = B F F.root) :
    ∃ y ∈ F.points, ¬ Connected F F.root y ∧ 2 ≤ half F y := by
  have root : F.root ∈ F.points :=
    ((auxiliary_support m F.root (show s.1 ≠ [] from Trace.nonempty v.2.1 false)).trans
      (d.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  have perm := List.perm_cons_erase (classes_mem _ root)
  obtain ⟨miss,_⟩ := List.nodup_cons.mp (perm.nodup (classes_nodup F))
  have sum_perm {l k : List Nat} (p : l.Perm k) : l.sum = k.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ ih jh => exact ih.trans jh
  rw [half_sum v d reg,sum_perm (perm.map (contribution F)),List.map_cons,List.sum_cons] at high
  have low : contribution F (Connected F F.root) ≤ 1 := by
    change half F F.root - 1 ≤ 1
    have := short_bound d reg root short
    omega
  apply Classical.byContradiction
  intro no
  have small : ∀ c ∈ (classes F).erase (Connected F F.root), contribution F c = 0 := by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_of_mem_erase hc))
    have out : ¬ Connected F F.root y := fun eq => miss ((same_class _ _).mpr eq ▸ hc)
    have le : ¬ 2 ≤ half F y := fun h => no ⟨y,hy,out,h⟩
    change half F y - 1 = 0
    omega
  have zero (cs : List (Point → Prop)) (all : ∀ c ∈ cs, contribution F c = 0) :
      (cs.map (contribution F)).sum = 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons,all c List.mem_cons_self,
        ih (fun _ m => all _ (List.mem_cons_of_mem _ m))]
  rw [zero _ small] at high
  omega

end Forest
end Qwe.Rauzy.Seven
