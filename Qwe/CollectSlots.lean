import Qwe.CollectSteps
namespace Qwe.Rauzy.Near.Collect

/-- Five ordered gaps per row. The slots contain the actual directed
words and all hidden cells, including the gaps after those cells. -/
structure Slots where
  a : Contents
  b : Contents
  c : Contents
  d : Contents
  e : Contents
  f : Contents
  g : Contents
  h : Contents
  j : Contents
  k : Contents

def Slots.labels (S : Slots) := Expansion.labels (fun
  | 0 => S.a | 1 => S.b | 2 => S.c | 3 => S.d | 4 => S.e
  | 5 => S.f | 6 => S.g | 7 => S.h | 8 => S.j | _ => S.k)

def seg (x : Nat) (s : Contents) (b := false) : Row :=
  ⟨x,b,s.first⟩ :: s.hidden

def start (i : Nat) (S : Slots) : State :=
  (seg 0 S.a ++ (seg i S.b ++ (seg 2 S.c ++ (seg 3 S.d ++ seg 4 S.e))),
   seg 4 S.f ++ (seg 2 S.g true ++ (seg 3 S.h true ++ (seg i S.j ++ seg 0 S.k))))

def finish (i : Nat) (S : Slots) : State :=
  (seg 0 S.a ++ (seg 2 S.c ++ (seg i S.b.rev ++ (seg 3 S.d ++ seg 4 S.e))),
   seg 4 S.f ++ (seg 2 S.h.rev true ++ (seg i S.g ++ (seg 3 S.j true ++ seg 0 S.k))))

variable {i : Nat} {S : Slots}

theorem source (i : Nat) (S : Slots) : expandState S.labels (outer i) = start i S := by
  simp only [expandState,outer,expandRow_cons,show expandRow S.labels [] = [] from rfl,List.append_nil]
  rfl

theorem target (i : Nat) (S : Slots) : expandState S.labels (center i) = finish i S := by
  simp only [expandState,center,expandRow_cons,show expandRow S.labels [] = [] from rfl,List.append_nil]
  rfl

private theorem top_reorder (i : Nat) (u v w : List Nat) :
    (i :: (u ++ (2 :: (v ++ w)))).Perm (2 :: (v ++ (i :: (u.reverse ++ w)))) := by
  have p := List.perm_append_comm_assoc (i::u) (2::v) w
  have q := List.Perm.append_left (2::v)
    ((List.Perm.cons i (List.reverse_perm u).symm).append_right w)
  exact p.trans q

private theorem bottom_reorder (i : Nat) (u v w : List Nat) :
    (v ++ (3 :: (u ++ i :: w))).Perm (u.reverse ++ (i :: (v ++ 3 :: w))) := by
  have p := List.perm_append_comm_assoc (v ++ [3]) (u ++ [i]) w
  have q := ((List.reverse_perm u).symm.append_right [i]).append_right ((v ++ [3]) ++ w)
  simpa using p.trans q

theorem valid (h : Valid (start i S)) : Valid (finish i S) := by
  have rev (c : Contents) : c.rev.hidden.map Cell.name = (c.hidden.map Cell.name).reverse :=
    c.names_rev
  have lhs : (names (start i S).1).Perm (names (finish i S).1) := by
    simp only [start,finish,seg,names,List.map_append,List.map_cons,List.cons_append,rev]
    exact List.Perm.cons _ (List.Perm.append_left _ (top_reorder i _ _ _))
  have rhs : (names (start i S).2).Perm (names (finish i S).2) := by
    simp only [start,finish,seg,names,List.map_append,List.map_cons,List.cons_append,rev]
    exact List.Perm.cons _ (List.Perm.append_left _ (List.Perm.cons _ (bottom_reorder i _ _ _)))
  exact ⟨lhs.nodup h.1,lhs.symm.trans (h.2.trans rhs)⟩

theorem exchange (h : free i) (v : Valid (start i S)) :
    Cost 8 (start i S) (finish i S) ∧ Cost 6 (finish i S) (start i S) := by
  obtain ⟨go,back,v₁,v₂⟩ := costs h
  have w := valid v
  rw [←source] at v ⊢
  rw [←target] at w ⊢
  exact ⟨go.expand v₁ v w,back.expand v₂ w v⟩
end Qwe.Rauzy.Near.Collect
