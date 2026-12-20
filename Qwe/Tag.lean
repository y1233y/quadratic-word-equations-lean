import Qwe.Preprocess
import Qwe.BackDefs

/-! Give each constant occurrence its own number, and distinguish the
    two occurrences of each variable by a bit. -/
namespace Qwe.Dual

namespace Tag

def listing (cs : List (Nat × Nat)) (xs : List Nat) : List Occ :=
  cs.map Sum.inl ++ xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])

theorem hasVar {x : Nat} {u : Word} (h : occ x u = 1) : .var x ∈ u := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    by_cases eq : a = .var x
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih (by simpa [occ,eq] using h))

/-- Inductively remove both copies of each variable. Reinserting them
    at their original locations chooses an ordering without sorting the input. -/
theorem label (g : Val) (u : Word)
    (good : ∀ x, occ x u = 0 ∨ (occ x u = 2 ∧ g x ≠ [])) :
    ∃ (o : List Occ) (cs : List (Nat × Nat)) (xs : List Nat),
      o.map untag = u ∧ cs.Nodup ∧ xs.Nodup ∧ o.Perm (listing cs xs) ∧
      (∀ x ∈ xs, g x ≠ [] ∧ occ x u = 2) ∧
      cs.length = Pre.ncon u ∧ (∀ c ∈ cs, c.2 < cs.length) := by
  cases u with
  | nil => exact ⟨[],[],[],rfl,.nil,.nil,.nil,by simp,rfl,by simp⟩
  | cons a u =>
    cases a with
    | con c =>
      have sub : ∀ x, occ x u = 0 ∨ (occ x u = 2 ∧ g x ≠ []) := by
        intro x
        simpa [occ] using good x
      obtain ⟨o,cs,xs,eq,ndc,ndx,per,live,len,lt⟩ := label g u sub
      have miss : (c,cs.length) ∉ cs := fun m => Nat.lt_irrefl _ (lt _ m)
      refine ⟨.inl (c,cs.length) :: o,(c,cs.length) :: cs,xs,?_,
        List.nodup_cons.mpr ⟨miss,ndc⟩,ndx,.cons _ per,?_,?_,?_⟩
      · simp [untag,eq]
      · intro x mx
        simpa [occ] using live x mx
      · simpa [Pre.ncon] using len
      · intro d md
        rcases List.mem_cons.mp md with rfl | md
        · simp
        · exact Nat.lt_succ_of_lt (lt d md)
    | var x =>
      have hx := good x
      simp only [occ, ↓reduceIte] at hx
      have tail : occ x u = 1 := by omega
      have nonempty : g x ≠ [] := (hx.resolve_left (by omega)).2
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (hasVar tail)
      have none : occ x (a ++ b) = 0 := by
        simp [occ] at tail
        rw [occ_append]
        omega
      have count (y : Nat) (hy : y ≠ x) :
          occ y (.var x :: (a ++ .var x :: b)) = occ y (a ++ b) := by
        simp [occ,Ne.symm hy]
      have sub : ∀ y, occ y (a ++ b) = 0 ∨ (occ y (a ++ b) = 2 ∧ g y ≠ []) := by
        intro y
        by_cases eq : y = x
        · exact .inl (eq.symm ▸ none)
        · rw [← count y eq]
          exact good y
      obtain ⟨o,cs,xs,eq,ndc,ndx,per,live,len,lt⟩ := label g (a ++ b) sub
      obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp eq
      have miss : x ∉ xs := by
        intro m
        have eq := (live _ m).2
        omega
      refine ⟨.inr (x,false) :: (p ++ .inr (x,true) :: q),cs,x::xs,?_,
        ndc,List.nodup_cons.mpr ⟨miss,ndx⟩,?_,?_,?_,lt⟩
      · simp [untag,hp,hq]
      · exact (List.Perm.cons _ List.perm_middle).trans
          ((List.Perm.cons _ (.cons _ per)).trans
            (List.perm_append_comm_assoc [.inr (x,false),.inr (x,true)]
              (cs.map Sum.inl) _))
      · intro y my
        rcases List.mem_cons.mp my with rfl | my
        · exact ⟨nonempty, by rw [occ,tail]; simp⟩
        · rw [count y (fun e => miss (e ▸ my))]
          exact live y my
      · simpa [Pre.ncon] using len
termination_by u.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem partition (t : System) (o : List Occ) (eq : o.map untag = symbols t) :
    ∃ r : Rows, forget r = t ∧ marks r = o := by
  induction t generalizing o with
  | nil =>
    have nil : o = [] := List.map_eq_nil_iff.mp eq
    exact ⟨[],rfl,nil.symm⟩
  | cons e t ih =>
    change o.map untag = (e.1 ++ e.2) ++ symbols t at eq
    obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp hu
    obtain ⟨r,fr,mr⟩ := ih _ hv
    exact ⟨(p,q)::r,by change (p.map untag,q.map untag) :: forget r = _; rw [fr,hp,hq],
      by change (p ++ q) ++ marks r = _; rw [mr]⟩

end Tag

theorem tag {t : System} {g : Val}
    (good : ∀ x, sysOcc x t = 0 ∨ (sysOcc x t = 2 ∧ g x ≠ [])) :
    ∃ (r : Rows) (cs : List (Nat × Nat)) (xs : List Nat),
      forget r = t ∧ cs.Nodup ∧ xs.Nodup ∧
      (marks r).Perm (cs.map Sum.inl ++ xs.flatMap (fun x => [Sum.inr (x,false),Sum.inr (x,true)])) ∧
      (∀ x ∈ xs, g x ≠ []) ∧ cs.length = constants t ∧
      (marks r).length = (symbols t).length := by
  have gu : ∀ x, occ x (symbols t) = 0 ∨ (occ x (symbols t) = 2 ∧ g x ≠ []) := by
    intro x
    rw [Pre.occ_symbols]
    exact good x
  obtain ⟨o,cs,xs,eq,ndc,ndx,per,live,len,_⟩ := Tag.label g _ gu
  obtain ⟨r,fr,mr⟩ := Tag.partition t _ eq
  refine ⟨r,cs,xs,fr,ndc,ndx,mr.symm ▸ per,fun x mx => (live x mx).1,len,?_⟩
  rw [mr,← eq,List.length_map]

end Qwe.Dual
