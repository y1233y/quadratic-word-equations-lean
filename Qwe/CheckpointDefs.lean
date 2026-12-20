import Qwe.Block
import Qwe.Pack
import Qwe.PotentialDefs

/-! Checkpoints of the elementary signed path. A chunk contains at
    least one transfer and has no checkpoint strictly between its ends. -/
namespace Qwe.Signed

def Ready (e : Eqn) : Prop :=
  ∃ (x y : Nat) (b d : Bool) (u v : Row),
    e = ((.var x,b)::u,(.var y,d)::v) ∧ x ≠ y ∧ 0 < count x e.2 ∧ 0 < count y e.1

inductive Chunk : Eqn → Eqn → Prop where
  | one {e f : Eqn} : Transfer e f → Chunk e f
  | cons {e f g : Eqn} : Transfer e f → ¬ Ready f → Chunk f g → Chunk e g

structure Rep (e : Eqn) (s : Rauzy.State) : Prop where
  valid : Rauzy.Valid s
  distinct : Rauzy.Distinct s
  unpack : Rauzy.unpack s ([],[]) = e
  left : order e e.1 = Rauzy.names s.1
  right : order e e.2 = Rauzy.names s.2

end Qwe.Signed
