import Qwe.Layout
import Qwe.Splice
import Qwe.Growth

/-! Reorient a reading in §4.2. Each fixed empty slot retains two ordered
ends. Both signs, on slots and on explicit links, must be flipped. -/
namespace Qwe.Dual

private def flipSign {X : Type} (p : X × Bool) := (p.1,!p.2)

def Line.snoc : Line → Nat × Bool → Slot → Line
  | .last s, x, a => .step s x (.last a)
  | .step s y t, x, a => .step s y (t.snoc x a)

def Line.rev : Line → Line
  | .last s => .last (flipSign s)
  | .step s x t => t.rev.snoc (flipSign x) (flipSign s)

def Reading.rev (a : Reading) : Reading := ⟨a.r,a.l,a.line.rev⟩

private theorem faces_snoc (u v : Occ) (t : Line) (x : Nat) (d : Bool) (a : Slot) :
    faces u v (t.snoc (x,d) a) =
      faces u (.inr (x,d)) t ++ [face a (.inr (x,!d)) v] := by
  induction t generalizing u with
  | last s => rfl
  | step s y t ih =>
    rcases y with ⟨i,e⟩
    rw [Line.snoc,faces,faces,List.cons_append,ih]

private theorem face_flip (u v : Occ) (a : Slot) :
    face (flipSign a) v u = face a u v := by
  rcases a with ⟨n,_ | _⟩ <;> rfl

private theorem faces_reverse (u v : Occ) (t : Line) :
    faces v u t.rev = (faces u v t).reverse := by
  induction t generalizing u with
  | last s => simp [Line.rev,faces,face_flip]
  | step s y t ih =>
    rcases y with ⟨i,e⟩
    rw [Line.rev,flipSign,faces_snoc,ih,faces,List.reverse_cons]
    rw [Bool.not_not,face_flip]

theorem Reading.faces_rev (a : Reading) : a.rev.faces.Perm a.faces := by
  unfold Reading.faces Reading.rev
  rw [faces_reverse]
  exact List.reverse_perm _

private theorem names_snoc (t : Line) (x : Nat × Bool) (a : Slot) :
    names (t.snoc x a) = names t ++ [x.1] := by
  induction t with
  | last s => rfl
  | step s y t ih => rw [Line.snoc,names,names,List.cons_append,ih]

private theorem names_reverse (t : Line) : names t.rev = (names t).reverse := by
  induction t with
  | last s => rfl
  | step s x t ih => rw [Line.rev,names_snoc,ih,names,List.reverse_cons]; rfl

theorem Reading.names_rev (a : Reading) : a.rev.names.Perm a.names := by
  unfold Reading.names Reading.rev
  rw [names_reverse]
  exact List.reverse_perm _


private theorem encode_snoc (t : Line) (x : Nat) (d : Bool) (a : Slot) :
    encode (t.snoc (x,d) a) = encode t ++ (.con x,d) :: slotRow a := by
  induction t with
  | last s => rfl
  | step s y t ih =>
    rcases y with ⟨i,e⟩
    rw [Line.snoc,encode,encode,List.append_assoc,List.cons_append,ih]

private theorem slot_flip (s : Slot) : slotRow (flipSign s) = Signed.bar (slotRow s) := by
  rcases s with ⟨_ | _,d⟩ <;> rfl

theorem Line.encode_rev (t : Line) : encode t.rev = Signed.bar (encode t) := by
  induction t with
  | last s => exact slot_flip s
  | step s y t ih =>
    rcases y with ⟨i,e⟩
    rw [Line.rev,flipSign,encode_snoc,ih,slot_flip,encode,Signed.bar_append]
    simp [Signed.bar]

theorem Reading.row_rev (a : Reading) : a.rev.row = Signed.bar a.row :=
  a.line.encode_rev

theorem Reading.expand_rev (a : Reading) (z : Signed.Assignment) :
    Signed.expand z a.rev.row = revWord (Signed.expand z a.row) := by
  rw [Reading.row_rev,Signed.expand_bar]
  rfl

end Qwe.Dual
