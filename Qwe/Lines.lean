import Qwe.Layout
import Qwe.Splice

/-! §4.2. Attach each matched slot to its unique traversal occurrence.
The direction recorded in the reading is relative to the order of the
face, so restoring the faces preserves even the order of the two ends. -/
namespace Qwe.Dual

private theorem face_take {x y : Occ} {m : List Face} {t : List (Occ × Occ)}
    (h : Same ((x,y)::t) (m.map Prod.snd)) :
    ∃ s : Slot, ∃ r : List Face, (face s x y :: r).Perm m ∧ Same t (r.map Prod.snd) := by
  rcases h.mem (List.mem_cons_self ..) with f | f
  · obtain ⟨⟨n,u⟩,a,e⟩ := List.mem_map.mp f
    change u = (x,y) at e
    subst u
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp a
    have p : (l ++ (n,x,y) :: r).Perm ((n,x,y) :: (l ++ r)) := List.perm_middle
    exact ⟨(n,false),l ++ r,p.symm,(h.trans (.of_perm (p.map Prod.snd))).cons_inv⟩
  · obtain ⟨⟨n,u⟩,a,e⟩ := List.mem_map.mp f
    change u = (y,x) at e
    subst u
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp a
    have p : (l ++ (n,y,x) :: r).Perm ((n,y,x) :: (l ++ r)) := List.perm_middle
    exact ⟨(n,true),l ++ r,p.symm,
      ((Same.flip y x _).trans (h.trans (.of_perm (p.map Prod.snd)))).cons_inv⟩

private theorem line_take (x y : Occ) (w : List (Nat × Bool))
    {m : List Face} {t : List (Occ × Occ)}
    (h : Same (adj x w y ++ t) (m.map Prod.snd)) :
    ∃ a : Line, ∃ r : List Face, (faces x y a ++ r).Perm m ∧ names a = w.map Prod.fst ∧
      Same t (r.map Prod.snd) := by
  induction w generalizing x m with
  | nil =>
    rw [adj] at h
    obtain ⟨s,r,p,q⟩ := face_take h
    exact ⟨.last s,r,p,rfl,q⟩
  | cons u w ih =>
    rcases u with ⟨i,d⟩
    rw [adj,List.cons_append] at h
    obtain ⟨s,r,p,q⟩ := face_take h
    obtain ⟨a,f,eq,n,same⟩ := ih _ q
    exact ⟨.step s (i,d) a,f,(eq.cons _).trans p, congrArg (List.cons i) n,same⟩

theorem attach_lines (ps : List (Strand CTag Nat)) {m : List Face}
    (h : Same (ps.flatMap edges) (m.map Prod.snd)) :
    ∃ rs : List Reading, (rs.flatMap Reading.faces).Perm m ∧
      rs.flatMap Reading.ends = ps.flatMap ends ∧
      rs.flatMap Reading.names = (ps.flatMap Strand.word).map Prod.fst := by
  induction ps generalizing m with
  | nil =>
    have cap := List.Perm.length_eq h
    simp [symmList] at cap
    have e : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], .of_eq e.symm,rfl,rfl⟩
  | cons p ps ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨a,r,eq,n,same⟩ := line_take (.inl p.left) (.inl p.right) p.word h
    obtain ⟨rs,fr,en,nm⟩ := ih same
    refine ⟨⟨p.left,p.right,a⟩ :: rs, (fr.append_left _).trans eq, ?_, ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons,en]
      rfl
    · rw [List.flatMap_cons, List.flatMap_cons, List.map_append,nm]
      exact congrArg (· ++ _) n

/-- Read the contracted graph using every slot exactly once, including
the empty slots. -/
theorem lines (m : List Face) (cs : List CTag) (xs : List Nat)
    (inc : (ports (m.map Prod.snd)).Perm
      (cs.map Sum.inl ++ xs.flatMap (fun x => [Sum.inr (x,false),Sum.inr (x,true)])))
    (root : Rooted (m.map Prod.snd)) (uniq : xs.Nodup) :
    ∃ rs : List Reading, (rs.flatMap Reading.faces).Perm m ∧
      (rs.flatMap Reading.ends).Perm cs ∧ (rs.flatMap Reading.names).Perm xs := by
  obtain ⟨ps,h,e,w⟩ := splice _ cs xs inc root uniq
  obtain ⟨rs,f,en,n⟩ := attach_lines ps h
  exact ⟨rs,f,.trans (.of_eq en) e,.trans (.of_eq n) w⟩

end Qwe.Dual
