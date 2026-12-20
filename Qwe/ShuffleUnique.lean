import Qwe.ShuffleRead

/-! Determinacy for the full signed step, used to read a proposed
sequence of marker moves back into the two original lists. -/
namespace Qwe.Rauzy.Shuffle

private theorem focus {x y : Cell} {p q l r : Row}
    (nd : (names (p ++ x::l)).Nodup) (e : p ++ x::l = q ++ y::r)
    (same : x.name = y.name) : p = q ∧ x = y ∧ l = r := by
  have idx {z : Cell} {u v : Row} (h : (names (u ++ z::v)).Nodup) :
      (names (u ++ z::v)).idxOf z.name = u.length := by
    rw [names,List.map_append,List.nodup_append] at h
    have no : z.name ∉ u.map Cell.name :=
      fun a => h.2.2 _ a _ (List.mem_cons_self ..) rfl
    simp [names,List.idxOf_append,no]
  have h := idx nd
  rw [e,same,idx (e ▸ nd)] at h
  obtain ⟨eq,t⟩ := List.append_inj e h.symm
  exact ⟨eq,List.cons.inj t⟩

theorem win_same {u v r t : Row} (nd : (names v).Nodup)
    (p : Win u v r) (q : Win u v t) : r = t := by
  cases p with
  | @pos x y g w a c ne =>
    generalize eq : y :: (a ++ ⟨x.name,x.sign,g⟩ :: c) = z at q
    cases q with
    | pos ne' =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨rfl,k,rfl⟩ := focus (List.nodup_cons.mp nd).2 h rfl
      rw [k]
    | neg ne' =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨_,k,_⟩ := focus (List.nodup_cons.mp nd).2 h rfl
      simp at k
  | @neg x y g w a c ne =>
    generalize eq : y :: (a ++ ⟨x.name,!x.sign,g⟩ :: c) = z at q
    cases q with
    | pos ne' =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨_,k,_⟩ := focus (List.nodup_cons.mp nd).2 h rfl
      simp at k
    | neg ne' =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨rfl,k,rfl⟩ := focus (List.nodup_cons.mp nd).2 h rfl
      obtain ⟨_,_,rfl⟩ := Cell.mk.inj k
      rfl

theorem turn_same {s t z : State} {b : Bool} (v : Valid s)
    (h : Turn s b t) (k : Turn s b z) : t = z := by
  cases h with
  | top w _ => cases k with
    | top q _ => rw [win_same (v.2.nodup v.1) w q]
  | bottom w _ => cases k with
    | bottom q _ => rw [win_same v.1 w q]

end Qwe.Rauzy.Shuffle
