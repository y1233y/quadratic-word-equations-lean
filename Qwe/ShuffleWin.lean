import Qwe.ShuffleDefs

/-! The signed win formula with an accumulated prefix. In a negative
reading, a gap after the last atom is supplied by its context. -/
namespace Qwe.Rauzy.Shuffle

def first (p : Row) (t : Cell) := p.headD t

private theorem head_shape (p w : Row) (t : Cell) :
    ∃ r, (p ++ [t]) ++ w = first p t :: r := by
  cases p <;> exact ⟨_,rfl⟩

private theorem head_reverse (p : Row) (t : Cell) :
    ∃ u, ∀ g : Signed.Row, chain true p t g =
      u ++ [⟨(first p t).name,!(first p t).sign,g⟩] := by
  cases p with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons c p => exact ⟨chain true p t (Signed.bar c.gap),fun _ => rfl⟩

private theorem reverse_context (p : Row) (g : Signed.Row) :
    ∃ h r, ∀ q t, chain true (p ++ q) t g = chain true q t h ++ r := by
  induction p generalizing g with
  | nil => exact ⟨g,[],by simp⟩
  | cons c p ih =>
    obtain ⟨h,r,e⟩ := ih (Signed.bar c.gap)
    exact ⟨h,r ++ [⟨c.name,!c.sign,g⟩],fun q t => by rw [List.cons_append,chain,e,List.append_assoc]⟩

variable {p d w u v : Row} {x y : Cell} {g : Signed.Row}

theorem insert (neg : Bool) (diff : (first p x).name ≠ y.name) :
    Win ((p ++ [x]) ++ w)
      (y :: (u ++ chain neg (d ++ p) x g ++ v))
      (u ++ chain neg ((d ++ [y]) ++ p) x g ++ v) := by
  obtain ⟨r,shape⟩ := head_shape p w x
  rw [shape]
  cases neg with
  | false =>
    have cut : ∃ h z, p ++ [⟨x.name,x.sign,g⟩] =
        ⟨(first p x).name,(first p x).sign,h⟩ :: z := by
      cases p <;> exact ⟨_,_,rfl⟩
    obtain ⟨h,z,eq⟩ := cut
    have hy := Win.pos (w := r) (u := u ++ d) (v := z ++ v) (g := h) diff
    simpa [chain,List.append_assoc,eq] using hy
  | true =>
    obtain ⟨h,r',e⟩ := reverse_context d g
    obtain ⟨k,eq⟩ := head_reverse p x
    rw [List.append_assoc d [y],List.singleton_append,e,e,chain,eq,eq]
    simpa [List.append_assoc] using
      Win.neg (w := r) (u := u ++ k) (v := r' ++ v) (g := h) diff

def result (neg : Bool) (p d : Row) (x y : Cell) (g : Signed.Row) :=
  if neg then
    chain true p x (Signed.bar y.gap) ++ chain true d y g
  else
    chain false d y y.gap ++ chain false p x g

theorem close (neg : Bool) (diff : (first p x).name ≠ y.name) :
    Win ((p ++ [x]) ++ w)
      (y :: (u ++ chain neg (d ++ p) x g ++ v))
      (u ++ result neg p d x y g ++ v) := by
  have h := insert (g := g) (d := d) (w := w) (u := u) (v := v) neg diff
  have eq : chain neg ((d ++ [y]) ++ p) x g = result neg p d x y g := by
    cases neg with
    | false => simp [result,chain]
    | true =>
      obtain ⟨h,r',e⟩ := reverse_context d g
      rw [List.append_assoc d [y],List.singleton_append,e,chain]
      have eq := e [] y
      simp only [List.append_nil,chain] at eq
      simp [result,eq]
  rwa [eq] at h
end Qwe.Rauzy.Shuffle
