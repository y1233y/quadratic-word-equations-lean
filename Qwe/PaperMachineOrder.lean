import Qwe.PaperMachineScan

/-! Constructor programs for the regular-ordered input test in Corollary 3. -/
namespace Qwe.Bit.Model
open E Ordered

/-- Scan the remaining suffix, keeping both complete sides for occurrence counts. -/
theorem scan_program : Program (fun a : Word × Word × Word => scan a.1 a.2.1 a.2.2) := by
  apply E.program <|
    (arg.snd.snd.op .empty).ite ((bool true).pair E.nil) <|
      ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.op .tail))).recu).bind <|
        ((arg.fst.snd.snd.head (E.var zero)).op .var).ite
          ((((((arg.fst.snd.snd.head (E.var zero)).op .name).pair arg.fst.fst).call
            count_program).op .prev |>.op .null |>.both arg.snd.fst).pair
            (((((arg.fst.snd.snd.head (E.var zero)).op .name).pair arg.fst.snd.fst).call
              count_program).op .null |>.ite arg.snd.snd
                ((arg.fst.snd.snd.head (E.var zero)).cons arg.snd.snd)))
          arg.snd
  rintro ⟨w,v,l⟩
  cases l with
  | nil => exact ⟨rfl,Nat.zero_lt_one⟩
  | cons a l =>
    cases a with
    | con =>
      simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.bind,E.var,E.head,
        E.zero,E.bool,symbol,tag,scan]
    | var i =>
      have le : ((count i w).1 - 1 == 0) = decide ((count i w).1 ≤ 1) := by
        rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
        omega
      cases h : (count i v).1 <;>
        simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.bind,E.var,E.head,
          E.zero,E.call,E.bool,E.cons,E.both,symbol,tag,ident,scan,le,h] <;> omega

theorem compareWords_program :
    Program (fun a : Word × Word => compareWords a.1 a.2) := by
  apply E.program <|
    (arg.fst.op .empty).ite (arg.snd.op .empty) <|
      (arg.snd.op .empty).ite (bool false) <|
        (((arg.fst.head (E.var zero)).pair (arg.snd.head (E.var zero))).call eqSym_program).both
          (((arg.fst.op .tail).pair (arg.snd.op .tail)).recu)
  rintro ⟨u,v⟩
  cases u <;> cases v <;>
    simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.var,E.head,E.zero,
      E.call,E.bool,E.both,compareWords]

/-- Bind the two scan results once, using both their linearity flags and
their lists of common variables. -/
theorem inspectOrdered_program :
    Program (fun a : Nat × Eqn => Ordered.inspectOrdered a.1 a.2) := by
  apply E.program <|
    (((arg.snd.fst.pair (arg.snd.snd.pair arg.snd.fst)).call scan_program).pair
      ((arg.snd.snd.pair (arg.snd.fst.pair arg.snd.snd)).call scan_program)).bind <|
        (((arg.fst.call inspect_program).both arg.snd.fst.fst).both arg.snd.snd.fst).both
          ((arg.snd.fst.snd.pair arg.snd.snd.snd).call compareWords_program)
  rintro ⟨k,u,v⟩
  simp [E.op,E.arg,E.fst,E.snd,E.pair,E.bind,E.call,E.both,inspectOrdered] <;> omega

end Qwe.Bit.Model
