import Qwe.PaperMachine
namespace Qwe.Bit.Model
open E
theorem cmp_program : Program (fun t : Nat × Nat => cmp t.1 t.2) := by
  apply E.program <|
    (arg.fst.op .null).ite
      ((arg.snd.op .null).ite (arg.op (.ord .eq)) (arg.op (.ord .lt)))
      ((arg.snd.op .null).ite (arg.op (.ord .gt))
        (((arg.fst.op .prev).pair (arg.snd.op .prev)).recu))
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,cmp]

theorem eqSym_program : Program (fun a : Sym × Sym => eqSym a.1 a.2) := by
  apply E.program <|
    ((arg.fst.op .var).ite (arg.snd.op .var) ((arg.snd.op .var).op .neg)).ite
      ((((arg.fst.op .name).pair (arg.snd.op .name)).call cmp_program).op .eq)
      (bool false)
  rintro ⟨a,b⟩
  cases a <;> cases b <;>
    simp [E.ite,E.bool,E.op,E.arg,E.fst,E.snd,E.call,E.pair,eqSym,tag,ident]

theorem count_program : Program (fun a : Nat × Word => count a.1 a.2) := by
  apply E.program <|
    (arg.snd.op .empty).ite zero <|
      ((arg.fst.pair (arg.snd.op .tail)).recu).bind <|
        (((E.var arg.fst.fst).pair (arg.fst.snd.head (E.var zero))).call eqSym_program).ite
          (arg.snd.op .next) arg.snd
  rintro ⟨i,l⟩
  cases l with
  | nil => exact ⟨rfl,Nat.zero_lt_one⟩
  | cons a xs =>
    cases h : (eqSym (.var i) a).1 <;>
      simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.bind,E.var,E.head,
        E.zero,E.call,E.bool,symbol,count,h,Nat.add_comm]

theorem one_program : Program (fun a : Nat × Word × Sym => validOne a.1 a.2.1 a.2.2) := by
  apply E.program <|
    (arg.snd.snd.op .var).ite
      ((((((arg.snd.snd.op .name).pair arg.snd.fst).call count_program).op .prev).op .prev).op .null)
      ((((arg.snd.snd.op .name).pair arg.fst).call cmp_program).op .lt)
  rintro ⟨k,w,a⟩
  cases a <;> simp [E.ite,E.op,E.arg,E.fst,E.snd,E.pair,E.call,ident,tag,validOne] <;> rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq] <;> omega

theorem tests_program : Program (fun a : Nat × Word × Word => allTests a.1 a.2.1 a.2.2) := by
  apply E.program <|
    (arg.snd.snd.op .empty).ite (bool true) <|
       ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.head (E.var zero)))).call one_program).both
         ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.op .tail))).recu)
  rintro ⟨k,w,l⟩
  cases l <;> simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.call,E.var,E.zero,E.head,E.both,E.bool,allTests]

theorem append_program : Program (fun a : Word × Word => (a.1 ++ a.2,a.1.length + 1)) := by
  apply E.program <|
    (arg.fst.op .empty).ite arg.snd
      ((arg.fst.head (E.var zero)).cons (((arg.fst.op .tail).pair arg.snd).recu))
  rintro ⟨l,w⟩
  cases l <;> simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.cons,E.var,E.zero,E.bool,E.head]

theorem inspect_program : Program (fun a : Nat × Eqn => inspect a.1 a.2) := by
  apply E.program <|
    (arg.snd.call append_program).bind <|
      ((((arg.fst.fst.op .prev).op .null).op .neg).both
        ((arg.fst.fst.pair (arg.snd.pair arg.snd)).call tests_program))
  rintro ⟨k,u,v⟩
  rcases k with _|_|k <;> simp [E.op,E.arg,E.fst,E.snd,E.pair,E.bind,E.call,E.both,inspect]

end Qwe.Bit.Model
