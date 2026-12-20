import Qwe.Layout

/-! The expanded paths P_a for a common reading. -/
namespace Qwe.Dual

structure Graph where
  lab : Nat → Nat
  name : Nat → Nat
  tip : Nat → Bool → Nat

inductive Track (g : Graph) :
    Nat → Nat → List Signed.Letter → List Nat → List Nat → Prop where
  | single (a : Nat) : Track g a a [] [a] []
  | step {a b c x e : Nat} {d : Bool} {w vs es}
    (name : g.name e = x) (left : g.tip e d = a) (right : g.tip e (!d) = b)
    (rest : Track g b c w vs es) :
    Track g a c ((x,d)::w) (a::vs) (e::es)

structure Sheet where
  q : Reading × Reading
  vs : List Nat
  es : List Nat

def Sheet.reading (b : Bool) (q : Sheet) := if b then q.q.2 else q.q.1

structure Board (cs : List CTag) (p : Paired) (z : Signed.Assignment)
    (letter : CTag → Nat := Prod.fst) where
  g : Graph
  mark : CTag → Nat
  paths : List Sheet
  eq : paths.map Sheet.q = p
  ndV : (paths.flatMap Sheet.vs).Nodup
  ndE : (paths.flatMap Sheet.es).Nodup
  len : (paths.flatMap Sheet.vs).length = Signed.H z (equations p) + p.length
  same : ∀ e ∈ paths.flatMap Sheet.es, g.lab (g.tip e false) = g.lab (g.tip e true)
  lab : ∀ c ∈ cs, g.lab (mark c) = letter c
  track : ∀ i ∈ paths, ∀ b,
    Track g (mark (i.reading b).l) (mark (i.reading b).r)
      (Signed.expand z (i.reading b).row) i.vs i.es

end Qwe.Dual
