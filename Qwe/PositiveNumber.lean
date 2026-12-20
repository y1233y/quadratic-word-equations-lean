import Qwe.PositiveLiftSwitch

/-! Relabel the bounded projection by top positions and undo this
temporary relabeling on both original rows. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

def pos (a : Row) (i : Nat) := a.idxOf i + 1
def inv (a : Row) (i : Nat) := (a[i-1]?).getD 0

theorem recover (m : x ∈ a) : inv a (pos a x) = x := by
  simp [inv,pos,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m)]

theorem sorted (nd : a.Nodup) : a.map (pos a) = Local.indices a.length := by
  apply List.ext_getElem
  · simp [Local.indices]
  · intro j l r
    simp [Local.indices,pos,nd.idxOf_getElem]

private theorem rank (h : u ⊆ a) (m : x ∈ a) :
    (u.map (pos a)).idxOf (pos a x) = u.idxOf x := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    have mt := h List.mem_cons_self
    have e : pos a y = pos a x ↔ y = x :=
      ⟨fun e => by rw [←recover m,←recover mt,e],fun e => congrArg _ e⟩
    simp [List.idxOf_cons,e,ih (fun _ m => h (List.mem_cons_of_mem _ m))]

theorem renumber (h : Basic a b) (s : Pattern.Six a b) :
    Pattern.Six (a.map (pos a)) (b.map (pos a)) := by
  have same (x y) (m : x ∈ a) (n : y ∈ a) :
      Pattern.Same (a.map (pos a)) (b.map (pos a)) (pos a x) (pos a y) ↔
      Pattern.Same a b x y := by
    simp only [Pattern.Same,rank (List.Subset.refl _) m,rank (List.Subset.refl _) n,
      rank h.perm.symm.subset m,rank h.perm.symm.subset n]
  obtain ⟨x,m,⟨i,mi,hi⟩,y,my,z,mz,l,r,n⟩ := s
  exact ⟨_,List.mem_map_of_mem m,⟨_,List.mem_map_of_mem mi,fun e => hi ((same x i m mi).mp e)⟩,
    _,List.mem_map_of_mem my,_,List.mem_map_of_mem mz,(same _ _ m my).mpr l,
    (same _ _ m mz).mpr r,fun e => n ((same _ _ my mz).mp e)⟩

private theorem after_map (h : b ⊆ a) (m : x ∈ a) :
    after (pos a x) (b.map (pos a)) = (after x b).map (pos a) := by
  induction b with
  | nil => rfl
  | cons i u ih =>
    have mt := h List.mem_cons_self
    have e : pos a i = pos a x ↔ i = x :=
      ⟨fun e => by rw [←recover m,←recover mt,e],fun e => congrArg _ e⟩
    simp [after,e,ih (fun _ m => h (List.mem_cons_of_mem _ m))]
    split <;> rfl

private theorem undo_table (h : b ⊆ a) (g : Nat → Row) :
    expandBy (inv a) (g ∘ inv a) (b.map (pos a)) = expandBy id g b := by
  unfold expandBy
  rw [List.flatMap_map]
  apply flat_eq
  intro i m
  simp [recover (h m)]

theorem small_pick (h : Basic a b) (s : Pattern.Six a b) (size : a.length ≤ 7)
    (head : a.head? = some y) (m : x ∈ a) (free : after x b ≠ some y)
    (p q : Nat) (g r : Nat → Row) (pre : Row) :
    ∃ c d, Walk 16 (p::(expandBy id g a ++ [q])) (q::(pre ++ expandBy id r b ++ [p]))
      (p::x::(c ++ [q])) (q::(d ++ [p])) := by
  have norm := sorted h.nodup
  have t := renumber h s
  have mem : pos a x ∈ a.map (pos a) := List.mem_map_of_mem m
  rw [norm] at t mem
  have inside := (h.perm.symm.map (pos a)).trans (List.Perm.of_eq norm)
  have no : after (pos a x) (b.map (pos a)) ≠ some 1 := by
    rw [after_map h.perm.symm.subset m]
    intro eq
    obtain ⟨j,e,ej⟩ := Option.map_eq_some_iff.mp eq
    have y₁ := List.mem_of_mem_head? head
    have hit : pos a y = 1 := by
      obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp head
      simp [pos]
    have mj := h.perm.mem_iff.mpr (after_mem e).2
    have same : j = y := by rw [←recover y₁,←recover mj,ej,hit]
    exact free (same ▸ e)
  obtain ⟨k,yes⟩ := Check.all_small size _ (Entry.included_order inside) t _ mem no
  rw [←norm] at yes
  have act := Check.path (inv a) (g ∘ inv a) (r ∘ inv a) p q pre yes
  rw [undo_table (List.Subset.refl _),undo_table h.perm.symm.subset,recover m] at act
  exact act

end Qwe.Rauzy.Plain
