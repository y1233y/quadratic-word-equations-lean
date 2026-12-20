import Qwe.SevenParityRead
import Qwe.PaperSevenParity

/-! §9.1. Number the fourteen points starting at the root. Read
the smaller endpoint of each gap. Transport these same two orders
to any common injective labelling of the gaps. -/
namespace Qwe.Rauzy.Seven
open Parity Qwe.PaperExchange.SevenParity

theorem four_terms :
    summands (representative false) = (20,18,9,3) ∧
    summands (representative true) = (20,17,9,3) := by decide +kernel

theorem row_terms :
    (tags Qwe.PaperExchange.SevenParity.label (labelled (representative false)).1 = [12,8,10,4,2,6,0] ∧
     tags Qwe.PaperExchange.SevenParity.label (labelled (representative true)).1 = [12,10,4,6,2,8,0]) ∧
    (tags Qwe.PaperExchange.SevenParity.label (labelled (representative false)).2 = [1,5,3,9,11,7,0] ∧
     tags Qwe.PaperExchange.SevenParity.label (labelled (representative true)).2 = [1,7,3,5,11,9,0]) := by decide +kernel

private theorem reorder {u v : List Nat} (f : Nat → Nat) (nd : (u.map f).Nodup)
    (p : u.Perm v) (un : u.Nodup) :
    (inv (u.map f) + inv (v.map f)) % 2 = (inv u + inv v) % 2 := by
  refine relabel p un f ?_
  intro i hi j hj eq
  obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨s,hs,rfl⟩ := List.mem_iff_getElem.mp hj
  have same : r = s := by
    apply (nd.getElem_inj (hi := by simpa) (hj := by simpa)).mp
    simpa only [List.getElem_map]
  subst s
  rfl

private def upper (a b c d e f g : Nat) : Nat → Nat
  | 12 => a
  | 8 => b
  | 10 => c
  | 4 => d
  | 2 => e
  | 6 => f
  | _ => g

private def lower (a b c d e f g : Nat) : Nat → Nat
  | 1 => a
  | 5 => b
  | 3 => c
  | 9 => d
  | 11 => e
  | 7 => f
  | _ => g

theorem top_order {a b c d e f g : Nat} (nd : [a,b,c,d,e,f,g].Nodup) :
    (inv [a,b,c,d,e,f,g] + inv [a,c,d,f,e,b,g]) % 2 = 1 := by
  refine (reorder (u := [12,8,10,4,2,6,0]) (v := [12,10,4,6,2,8,0])
    (upper a b c d e f g) nd (by decide) (by decide)).trans ?_
  rw [←row_terms.1.1,←row_terms.1.2]
  change ((summands (representative false)).2.1 + (summands (representative true)).2.1) % 2 = 1
  rw [four_terms.1,four_terms.2]
  decide

theorem bottom_order {a b c d e f g : Nat} (nd : [a,b,c,d,e,f,g].Nodup) :
    (inv [a,b,c,d,e,f,g] + inv [a,f,c,b,e,d,g]) % 2 = 0 := by
  refine (reorder (u := [1,5,3,9,11,7,0]) (v := [1,7,3,5,11,9,0])
    (lower a b c d e f g) nd (by decide) (by decide)).trans ?_
  rw [←row_terms.2.1,←row_terms.2.2]
  change ((summands (representative false)).2.2.1 + (summands (representative true)).2.2.1) % 2 = 0
  rw [four_terms.1,four_terms.2]
  decide

end Qwe.Rauzy.Seven
