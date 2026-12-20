import Qwe.PaperMachine

/-! Constructor programs for the two bit readers. The numeral and word
readers return the unread suffix along with the parsed value. A bind
saves each such result before either of its two fields is used. -/
namespace Qwe.Bit.Model
open E

/-- Build the unary fuel for both word readers in a single traversal. -/
theorem fuel_program : Program (fun s : Stream => (s.length + 1, s.length + 1)) := by
  apply E.program <|
    (arg.op .empty).ite (zero.op .next) (((arg.op .tail).recu).op .next)
  intro s
  cases s <;> simp [E.ite,E.arg,E.op,E.zero,E.recu]

theorem numeral_program : Program (fun s => (numeral s, numberTime s)) := by
  apply E.program <|
    (arg.op .empty).ite E.none <|
      (arg.head (bool false)).ite
        ((arg.op .tail).recu.bind <|
          (arg.snd.op .exists_).ite
            (let p := arg.snd.get (zero.pair nil)
             ((p.fst.op .next).pair p.snd).op .some)
            E.none)
        ((zero.pair (arg.op .tail)).op .some)
  intro s
  rcases s with _|⟨b,s⟩
  · exact ⟨rfl,Nat.zero_lt_one⟩
  cases b with
  | false => exact ⟨rfl,Nat.zero_lt_one⟩
  | true =>
    cases h : numeral s <;>
      simp [E.ite,E.arg,E.op,E.head,E.bool,E.recu,E.bind,E.snd,E.get,E.fst,E.pair,E.zero,
        E.nil,E.none,numeral,numberTime,h,Nat.add_comm]

/-- The recursive argument is the suffix returned by the numeral reader.
The fuel test precedes the inspection of the next token. -/
theorem word_program : Program (fun a : Nat × Stream => (readWord a.1 a.2, wordTime a.1 a.2)) := by
  apply E.program <|
    (arg.fst.op .null).ite E.none <|
    (arg.snd.op .empty).ite E.none <|
    (arg.snd.head (bool false)).ite
      (((arg.snd.op .tail).op .empty).ite E.none <|
        (((arg.snd.op .tail).op .tail).call numeral_program).bind <|
        (arg.snd.op .exists_).ite
          ((((arg.fst.fst.op .prev).pair (arg.snd.get (zero.pair nil)).snd).recu).bind <|
            (arg.snd.op .exists_).ite
              (let b := (arg.fst.fst.snd.op .tail).head (bool false)
               let j := (arg.fst.snd.get (zero.pair nil)).fst
               let p := arg.snd.get (nil.pair nil)
               ((((b.pair j).op .sym).cons p.fst).pair p.snd).op .some)
              E.none)
          E.none)
      ((nil.pair (arg.snd.op .tail)).op .some)
  rintro ⟨f,s⟩
  cases f with
  | zero => exact ⟨rfl,Nat.zero_lt_one⟩
  | succ f =>
    match s with
    | [] | [true] | false::_ => exact ⟨rfl,Nat.zero_lt_one⟩
    | true::b::xs =>
      cases hn : numeral xs with
      | none =>
        simp [E.ite,E.arg,E.op,E.fst,E.snd,E.head,E.bool,E.call,E.bind,E.none,
          E.pair,readWord,wordTime,hn] <;> omega
      | some p =>
        obtain ⟨j,ys⟩ := p
        cases hw : readWord f ys <;>
          simp [E.ite,E.arg,E.op,E.fst,E.snd,E.head,E.bool,E.call,E.bind,E.none,
            E.get,E.nil,E.pair,E.zero,E.recu,E.cons,readWord,wordTime,hn,hw] <;> omega

/-- Read the alphabet size and the two delimited words. A successful
second word is accepted only when it leaves no bits. -/
theorem parse_program : Program (fun s => (parse s, parseTime s)) := by
  apply E.program <|
    ((arg.call fuel_program).pair (arg.call numeral_program)).bind <|
    (arg.snd.snd.op .exists_).ite
      (((arg.snd.fst.pair (arg.snd.snd.get (zero.pair nil)).snd).call word_program).bind <|
        (arg.snd.op .exists_).ite
          (((arg.fst.snd.fst.pair (arg.snd.get (nil.pair nil)).snd).call word_program).bind <|
            (let p := arg.snd.get (nil.pair nil)
             let k := (arg.fst.fst.snd.snd.get (zero.pair nil)).fst
             let u := (arg.fst.snd.get (nil.pair nil)).fst
             ((arg.snd.op .exists_).both (p.snd.op .empty)).ite
               ((k.pair (u.pair p.fst)).op .some) E.none))
          E.none)
      E.none
  have first : ∀ n : Nat, n < 1+n+1 := by intro n; omega
  have bothWords : ∀ n m : Nat, n+m < 1+n+(1+m+1) := by intros; omega
  intro s
  cases hn : numeral s with
  | none =>
    simp [E.ite,E.arg,E.op,E.fst,E.snd,E.call,E.bind,E.none,E.pair,parse,parseTime,hn]
  | some p =>
    obtain ⟨k,ys⟩ := p
    cases hu : readWord (s.length+1) ys with
    | none =>
      simp [E.ite,E.arg,E.op,E.fst,E.snd,E.call,E.bind,E.none,E.pair,E.zero,E.nil,E.get,
        parse,parseTime,hn,hu]
      exact first _
    | some p =>
      obtain ⟨u,zs⟩ := p
      cases hv : readWord (s.length+1) zs with
      | none =>
        simp [E.ite,E.arg,E.op,E.fst,E.snd,E.call,E.bind,E.none,E.pair,E.zero,E.nil,E.get,E.both,
          parse,parseTime,hn,hu,hv] <;> exact bothWords _ _
      | some p =>
        obtain ⟨v,rest⟩ := p
        cases rest <;>
          simp [E.ite,E.arg,E.op,E.fst,E.snd,E.call,E.bind,E.none,E.pair,E.zero,E.nil,E.get,E.both,
            parse,parseTime,hn,hu,hv] <;> exact bothWords _ _

/-- The codes 000 through 100 designate the five commands. The other
three codes are rejected before calling the reader on the suffix. -/
theorem cert_program : Program (fun s => (readCert s, certTime s)) := by
  apply E.program <|
    (arg.op .empty).ite (nil.op .some) <|
    ((arg.op .tail).op .empty).ite E.none <|
    (((arg.op .tail).op .tail).op .empty).ite E.none <|
    (let a := arg.head (bool false)
     let b := (arg.op .tail).head (bool false)
     let c := ((arg.op .tail).op .tail).head (bool false)
     let legal := a.ite ((b.op .neg).both (c.op .neg)) (bool true)
     let cmd := a.ite (arg.op (.cmd .extendR)) <|
       b.ite (c.ite (arg.op (.cmd .extendL)) (arg.op (.cmd .cancel)))
         (c.ite (arg.op (.cmd .eraseR)) (arg.op (.cmd .eraseL)))
     legal.ite
       ((cmd.pair ((((arg.op .tail).op .tail).op .tail).recu)).bind <|
         (arg.snd.snd.op .exists_).ite
           ((arg.snd.fst.cons (arg.snd.snd.get nil)).op .some) E.none)
       E.none)
  intro s
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
  · exact ⟨rfl,Nat.zero_lt_one⟩
  · cases a <;> exact ⟨rfl,Nat.zero_lt_one⟩
  · cases a <;> cases b <;> exact ⟨rfl,Nat.zero_lt_one⟩
  · cases a <;> cases b <;> cases c <;> cases h : readCert xs <;>
      simp [E.ite,E.op,E.arg,E.pair,E.head,E.bool,E.both,E.none,E.nil,E.recu,E.bind,
        E.fst,E.snd,E.cons,E.get,readCert,certTime,h]

end Qwe.Bit.Model
