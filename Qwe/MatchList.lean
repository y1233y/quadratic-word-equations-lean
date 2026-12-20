import Std
namespace Qwe.Dual
variable {A B : Type} {l : List A} {k : List B}

theorem alignList (f : A → B) (h : (l.map f).Perm k) : ∃ m, l.Perm m ∧ m.map f = k := by
  induction k generalizing l with
  | nil =>
    have he := h.length_eq
    simp at he
    subst l; exact ⟨[],.rfl,rfl⟩
  | cons b k ih =>
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    obtain ⟨u,v,rfl⟩ := List.append_of_mem m
    have p : (u ++ a :: v).Perm (a :: (u ++ v)) := List.perm_middle
    obtain ⟨t,hp,eq⟩ := ih ((p.map f).symm.trans h).cons_inv
    exact ⟨a::t,p.trans (.cons _ hp),by rw [List.map_cons,eq]⟩

private theorem chooseMap [Inhabited A] (f : A → B) (m : List A) (nd : (m.map f).Nodup) :
    ∃ t : B → A, (∀ b ∈ m.map f, f (t b) = b) ∧ m = (m.map f).map t := by
  classical
  induction m with
  | nil => exact ⟨fun _ => default,by simp, rfl⟩
  | cons a m ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨t,ht,eq⟩ := ih nd.2
    let u : B → A := fun b => if b = f a then a else t b
    have hu (b) (m' : b ∈ m.map f) : u b = t b := by
      have hb : b ≠ f a := by intro h; exact nd.1 (h ▸ m')
      simp [u,hb]
    refine ⟨u,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with h | mem
      · subst b; simp [u]
      · rw [hu b mem, ht b mem]
    · rw [List.map_cons,List.map_cons,List.map_congr_left hu,← eq]
      simp [u]

theorem align [Inhabited A] (f : A → B) (h : (l.map f).Perm k) (nd : k.Nodup) :
    ∃ t : B → A, (∀ b ∈ k, f (t b) = b) ∧ l.Perm (k.map t) := by
  obtain ⟨m,p,rfl⟩ := alignList f h
  obtain ⟨t,inv,eq⟩ := chooseMap f m nd
  exact ⟨t,inv,eq ▸ p⟩

end Qwe.Dual
