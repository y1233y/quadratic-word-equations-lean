import Qwe.PaperMachineScan

/-! A replay program. The replacement parameter is either empty
or a loser followed by the winning variable. The recursive scan
can therefore prepend the replacement with at most two cons cells. -/
namespace Qwe.Bit.Model
open E

private def replacement (i : Nat) : Option Sym → Word
  | Option.none => []
  | some y => [y,.var i]

private theorem replace_program :
    Program (fun a : (Nat × Option Sym) × Word =>
      replace a.1.1 (replacement a.1.1 a.1.2) a.2) := by
  apply E.program <|
    (arg.snd.op .empty).ite E.nil
      ((arg.fst.pair (arg.snd.op .tail)).recu.bind
        ((((arg.fst.snd.head (E.con E.zero)).pair (E.var arg.fst.fst.fst)).call eqSym_program).ite
          ((arg.fst.fst.snd.op .exists_).ite
            ((arg.fst.fst.snd.get (E.con E.zero)).cons
              ((E.var arg.fst.fst.fst).cons arg.snd))
            arg.snd)
          ((arg.fst.snd.head (E.con E.zero)).cons arg.snd)))
  rintro ⟨⟨i,t⟩,w⟩
  cases w with
  | nil => simp [E.ite,E.op,E.arg,E.snd,E.nil,replace]
  | cons a w =>
    cases t <;> cases h : (eqSym a (.var i)).1 <;>
      simp [E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.bind,E.call,
        E.get,E.head,E.var,E.con,E.zero,E.bool,E.cons,symbol,replace,replacement,h]

/-- Dispatch one command. A missing head defaults to a constant, so
it fails the variable test. For extension and cancellation the other
required heads are checked explicitly before any symbol comparison. -/
theorem step_program : Program (fun a : Eqn × Cmd => step a.1 a.2) := by
  have scan := replace_program
  let p := fun a : Eqn × Cmd => step a.1 a.2
  let u : E p (Eqn × Cmd) Word := arg.fst.fst
  let v : E p (Eqn × Cmd) Word := arg.fst.snd
  let x := u.head (E.con E.zero)
  let y := v.head (E.con E.zero)
  let r := u.op .tail
  let s := v.op .tail
  let i := x.op .name
  let j := y.op .name
  let l := i.pair (E.none (C := Sym))
  let k := j.pair (E.none (C := Sym))
  let m := i.pair (y.op .some)
  let n := j.pair (x.op .some)
  let eraseL := (x.op .var).ite
    ((((l.pair r).call scan).pair ((l.pair v).call scan)).op .some)
    E.none
  let eraseR := (y.op .var).ite
    ((((k.pair u).call scan).pair ((k.pair s).call scan)).op .some)
    E.none
  let cancel := ((u.op .empty).op .neg).ite
    (((v.op .empty).op .neg).ite
      (((x.pair y).call eqSym_program).ite ((r.pair s).op .some) E.none)
      E.none)
    E.none
  let extendL := (x.op .var).ite
    ((v.op .empty).ite E.none
      (((y.pair x).call eqSym_program).ite E.none
        (((x.cons ((m.pair r).call scan)).pair ((m.pair s).call scan)).op .some)))
    E.none
  let extendR := (y.op .var).ite
    ((u.op .empty).ite E.none
      (((x.pair y).call eqSym_program).ite E.none
        ((((n.pair r).call scan).pair (y.cons ((n.pair s).call scan))).op .some)))
    E.none
  apply E.program <|
    (arg.snd.op (.check .eraseL)).ite eraseL
      ((arg.snd.op (.check .eraseR)).ite eraseR
        ((arg.snd.op (.check .cancel)).ite cancel
          ((arg.snd.op (.check .extendL)).ite extendL extendR)))
  rintro ⟨⟨a,b⟩,c⟩
  cases c <;> simp [p,E.ite,E.op,E.arg,E.snd]
  · cases a with
    | nil => simp [eraseL,x,u,E.ite,E.op,E.arg,E.fst,E.none,E.head,E.pair,
        E.con,E.zero,E.bool,symbol,tag,step]
    | cons z a =>
      cases z <;> simp [eraseL,l,i,r,x,u,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,
        E.head,E.pair,E.con,E.zero,E.bool,E.call,tag,ident,replacement,step] <;> omega
  · cases b with
    | nil => simp [eraseR,y,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,E.head,E.pair,
        E.con,E.zero,E.bool,symbol,tag,step]
    | cons z b =>
      cases z <;> simp [eraseR,k,j,s,y,u,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,
        E.head,E.pair,E.con,E.zero,E.bool,E.call,tag,ident,replacement,step] <;> omega
  · cases a <;> cases b <;>
      simp [cancel,r,s,x,y,u,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,
        E.head,E.pair,E.con,E.zero,E.bool,E.call,step] <;> split <;> simp_all <;> omega
  · cases a with
    | nil => simp [extendL,x,u,E.ite,E.op,E.arg,E.fst,E.none,E.head,E.pair,
        E.con,E.zero,E.bool,symbol,tag,step]
    | cons z a =>
      cases z <;> cases b <;>
        simp [extendL,m,i,r,s,x,y,u,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,
          E.head,E.pair,E.con,E.zero,E.bool,E.cons,E.call,tag,ident,replacement,step] <;>
        split <;> simp_all <;> omega
  · cases b with
    | nil => simp [extendR,y,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,E.head,E.pair,
        E.con,E.zero,E.bool,symbol,tag,step]
    | cons z b =>
      cases z <;> cases a <;>
        simp [extendR,n,j,r,s,x,y,u,v,E.ite,E.op,E.arg,E.fst,E.snd,E.none,
          E.head,E.pair,E.con,E.zero,E.bool,E.cons,E.call,tag,ident,replacement,step] <;>
        split <;> simp_all <;> omega

/-- Bind each step once. An invalid command returns immediately, so the
recursive activation is charged only after a successful command. -/
theorem execute_program :
    Program (fun a : Eqn × List Cmd => execute a.1 a.2) := by
  apply E.program <|
    (arg.snd.op .empty).ite
      ((arg.fst.fst.op .empty).both (arg.fst.snd.op .empty))
      (((arg.fst.pair (arg.snd.head (arg.op (.cmd .cancel)))).call step_program).bind
        ((arg.snd.op .exists_).ite
          (((arg.snd.get arg.fst.fst).pair (arg.fst.snd.op .tail)).recu)
          (E.bool false)))
  rintro ⟨e,cs⟩
  cases cs with
  | nil => simp [execute,E.ite,E.op,E.arg,E.fst,E.snd,E.both,E.pair]
  | cons c cs =>
    cases h : (step e c).1 <;>
      simp [execute,E.ite,E.op,E.arg,E.fst,E.snd,E.recu,E.pair,E.bind,E.call,
        E.head,E.get,E.bool,h] <;> omega

end Qwe.Bit.Model
