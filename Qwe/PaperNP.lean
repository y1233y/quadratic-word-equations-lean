import Qwe.PaperMachineRun
import Qwe.PaperMachineRead
import Qwe.PaperMachineOrder
import Qwe.PaperMachineStep

/-! Polynomial verification and many-one reductions on the same bit
strings. Time is bounded for every input, including malformed ones.
A time bound alone cannot make an arbitrary function a program. -/
namespace Qwe.Bit.Model
open E

abbrev Lang := Stream → Prop

def InNP (L : Lang) : Prop :=
  ∃ m : Stream × Stream → Bool × Nat, Realizes m ∧
    ∃ C k D j : Nat,
      (∀ s p : Stream, (m (s,p)).2 ≤ D * (s.length + p.length + 8)^j) ∧
      (∀ s, L s ↔ ∃ p : Stream, p.length ≤ C * (s.length+8)^k ∧ (m (s,p)).1 = true)

def Reduces (L K : Lang) : Prop :=
  ∃ f : Stream → Stream × Nat, Realizes f ∧
    (∀ s, L s ↔ K (f s).1) ∧
    ∃ C k : Nat, ∀ s, (f s).1.length ≤ C * (s.length+8)^k ∧
      (f s).2 ≤ C * (s.length+8)^k

def NPHard (K : Lang) : Prop := ∀ L : Lang, InNP L → Reduces L K
def NPComplete (K : Lang) : Prop := InNP K ∧ NPHard K

theorem verify_program
    (exe : Program (fun a : Eqn × List Cmd => execute a.1 a.2)) :
    Program (fun a : (Nat × Eqn) × List Cmd => verifyPair a.1.1 a.1.2 a.2) := by
  apply E.program <|
    (arg.fst.call inspect_program).ite
      ((arg.fst.snd.pair arg.snd).call exe) (bool false)
  rintro ⟨⟨k,e⟩,cs⟩
  cases h : (inspect k e).1 <;>
    simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.ite,E.bool,verifyPair,h] <;> omega

theorem machine_program
    (pa : Program (fun s => (parse s,parseTime s)))
    (ce : Program (fun s => (readCert s,certTime s)))
    (exe : Program (fun a : Eqn × List Cmd => execute a.1 a.2)) :
    Program (fun a : Stream × Stream => machine a.1 a.2) := by
  apply E.program <|
    ((arg.fst.call pa).pair (arg.snd.call ce)).bind <|
      ((arg.snd.fst.op .exists_).both (arg.snd.snd.op .exists_)).ite
        (((arg.snd.fst.get (zero.pair (nil.pair nil))).pair
          (arg.snd.snd.get nil)).call (verify_program exe))
        (bool false)
  rintro ⟨s,p⟩
  cases hp : parse s with
  | none =>
    cases hc : readCert p <;>
      simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.bind,E.ite,E.both,E.bool,machine,hp,hc]
  | some a =>
    obtain ⟨k,e⟩ := a
    cases hc : readCert p <;>
      simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.bind,E.ite,E.get,E.both,
        E.bool,E.zero,E.nil,machine,hp,hc] <;> omega

def literal {A B X : Type} {r : A → B × Nat} : Stream → E r X Stream
  | [] => nil
  | b :: t => (bool b).cons (literal t)

theorem literal_val {A B X : Type} {r : A → B × Nat} (s : Stream) (x : X) :
    (literal (r := r) s).val x = (s,0) := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [literal,E.cons,E.pair,E.op,E.bool,E.arg,ih]

theorem reduction_program
    (pa : Program (fun s => (parse s,parseTime s)))
    (io : Program (fun a : Nat × Eqn => Ordered.inspectOrdered a.1 a.2)) :
    Program Ordered.transduce := by
  apply E.program <|
    (arg.call pa).bind <| (arg.snd.op .exists_).ite
      (((arg.snd.get (zero.pair (nil.pair nil))).call io).ite arg.fst (literal Ordered.no))
      (literal Ordered.no)
  intro s
  cases hp : parse s with
  | none => simp [E.op,E.arg,E.snd,E.call,E.bind,E.ite,literal_val,Ordered.transduce,hp]
  | some a =>
    obtain ⟨k,e⟩ := a
    cases h : (Ordered.inspectOrdered k e).1 <;>
      simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.bind,E.ite,E.get,E.zero,
        E.nil,literal_val,Ordered.transduce,hp,h]

theorem membership (impl : Program (fun a : Stream × Stream => machine a.1 a.2))
    (time : ∀ s p, (machine s p).2 ≤ 14*(s.length+p.length+8)^3)
    {C : Nat} (spec : ∀ s, Language s ↔ ∃ p : Stream, p.length ≤ C*s.length^15 ∧
      (machine s p).1 = true) : InNP Language := by
  refine ⟨_,compile impl,C,15,14,3,time,fun s => ⟨fun ok => ?_,?_⟩⟩
  · obtain ⟨p,sz,run⟩ := (spec s).mp ok
    exact ⟨p,Nat.le_trans sz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),run⟩
  · rintro ⟨p,_,ok⟩
    exact machine_sound ok

/-- Charge one activation for the program sequencing the two stages. -/
def composeMap (f : Stream → Stream × Nat) (s : Stream) :=
  let r := f s
  let q := Ordered.transduce r.1
  (q.1, r.2 + q.2 + 1)

theorem compose_program {f : Stream → Stream × Nat} (first : Realizes f)
    (second : Realizes Ordered.transduce) : Realizes (composeMap f) := by
  obtain ⟨p,c,hp⟩ := first
  obtain ⟨q,d,hq⟩ := second
  refine ⟨_,.call d (.call c .arg),?_⟩
  intro k x n _ bound
  simp only [composeMap] at bound ⊢
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m,h,a⟩ := hp n x n (by omega) (by omega)
    obtain ⟨l,g,b⟩ := hq m (f x).1 m (by omega) (by omega)
    exact ⟨l,by simp only [run,unroll]; simp [run] at h g; simp [h,g],by omega⟩

theorem hardness (impl : Program Ordered.transduce)
    (cited : NPHard Ordered.Source) : NPHard Language := by
  intro L np
  obtain ⟨f,prog,correct,C,k,lim⟩ := cited L np
  have combined := Ordered.compose f correct lim
  refine ⟨_,compose_program prog (compile impl),fun s => (combined s).1,
    (C+16)+(C + 24*(C+8)^3)+1,k*3,?_⟩
  intro s
  obtain ⟨_,len,cost⟩ := combined s
  have one : 0 < (s.length+8)^(k*3) := Nat.pow_pos (by omega)
  have len' := Nat.le_trans len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (show 0 < s.length+8 by omega) (show k ≤ k*3 by omega)))
  simp only [composeMap,Nat.add_mul,Nat.one_mul]
  rw [Nat.add_mul] at len'
  rw [Nat.add_mul] at cost
  omega

end Qwe.Bit.Model
