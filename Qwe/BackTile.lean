import Qwe.BackTrack

/-!
# Partitioning the expanded path into slots

A tile stores a slot in the reference direction of its boundary pair.
An explicit constant edge is placed between two tiles. The partition
lemma records the endpoint condition for any occurrence map that takes
the two marks of each explicit edge to their intrinsic tips.
-/

namespace Qwe.Dual

structure Tile where
  tag : Face
  vs : List Nat
  es : List Nat

namespace Tile

variable {g : Graph} {z : Signed.Assignment} {a c : Nat} {vs es : List Nat}

def word (z : Signed.Assignment) : Option Nat → List Signed.Letter
  | none => []
  | some i => z i

def Valid (g : Graph) (z : Signed.Assignment) (f : Occ → Nat) (t : Tile) :=
  Track g (f t.tag.2.1) (f t.tag.2.2) (word z t.tag.1) t.vs t.es

def Assigned (g : Graph) (f : Occ → Nat) (ds : List Nat) :=
  ∀ e ∈ ds, ∀ b, f (.inr (g.name e,b)) = g.tip e b

private theorem spelling (z : Signed.Assignment) (s : Slot) :
    Signed.expand z (slotRow s) =
    if s.2 then Signed.bar (word z s.1) else word z s.1 := by
  obtain ⟨_|i,d⟩ := s <;> cases d <;> simp [Signed.expand, slotRow, Signed.read, word, Signed.bar]

private theorem one (s : Slot) (l r : Occ) (p : Track g a c (Signed.expand z (slotRow s)) vs es) :
    ∃ t : Tile, t.tag = face s l r ∧ vs.Perm t.vs ∧ es.Perm t.es ∧
      ∀ f : Occ → Nat, f l = a → f r = c → Valid g z f t := by
  rw [spelling] at p
  obtain ⟨i,d⟩ := s
  cases d with
  | false =>
    refine ⟨⟨_,vs,es⟩,rfl,.rfl,.rfl,?_⟩
    intro f h k
    change Track g (f l) (f r) (word z i) vs es
    rw [h,k]
    exact p
  | true =>
    refine ⟨⟨_,vs.reverse,es.reverse⟩,rfl,(List.reverse_perm _).symm,(List.reverse_perm _).symm,?_⟩
    intro f h k
    change Track g (f r) (f l) (word z i) vs.reverse es.reverse
    rw [h,k]
    change Track g a c (Signed.bar (word z i)) vs es at p
    simpa only [Signed.bar_bar] using p.reverse

private theorem expand_step (z : Signed.Assignment) (s : Slot) (x : Nat) (d : Bool) (t : Line) :
    Signed.expand z (encode (.step s (x,d) t)) =
      Signed.expand z (slotRow s) ++ (x,d) :: Signed.expand z (encode t) := by
  cases d <;> simp [encode,Signed.expand,Signed.read,Signed.bar]

theorem partition (t : Line) (l r : Occ)
    (p : Track g a c (Signed.expand z (encode t)) vs es) :
    ∃ (ts : List Tile) (ds : List Nat),
      ts.map Tile.tag = faces l r t ∧ ds.map g.name = names t ∧
      vs.Perm (ts.flatMap Tile.vs) ∧ es.Perm (ds ++ ts.flatMap Tile.es) ∧
      ∀ f : Occ → Nat, Assigned g f ds → f l = a → f r = c →
        ∀ q ∈ ts, Valid g z f q := by
  induction t generalizing a l vs es with
  | last s =>
    obtain ⟨q,h,v,e,y⟩ := one (z := z) s l r p
    refine ⟨[q],[],by simp [faces,h],rfl,by simpa,by simpa,?_⟩
    intro f _ hl hr w hw
    rw [List.mem_singleton.mp hw]
    exact y f hl hr
  | step s x t ih =>
    obtain ⟨x,d⟩ := x
    rw [expand_step] at p
    obtain ⟨b,u,e,v₁,v₂,e₁,e₂,rfl,rfl,m,nm,bl,br,j⟩ := p.split
    obtain ⟨q,tag,pv,pe,y⟩ := one s l (.inr (x,d)) m
    obtain ⟨ts,ds,ft,nt,vt,et,yt⟩ := ih (.inr (x,!d)) j
    refine ⟨q::ts,e::ds,by simp [faces,tag,ft],by simp [names,nm,nt],
      pv.append vt,?_,?_⟩
    · have u := pe.append (List.Perm.cons e et)
      exact u.trans (List.perm_middle.trans (List.Perm.cons e (List.perm_append_comm_assoc _ _ _)))
    · intro f good fl fr w hw
      have marks := good e List.mem_cons_self
      rw [nm] at marks
      rcases List.mem_cons.mp hw with rfl | hw
      · exact y f fl ((marks d).trans bl)
      · exact yt f (fun j hj => good j (List.mem_cons_of_mem _ hj))
          ((marks (!d)).trans br) fr w hw

end Tile
end Qwe.Dual
