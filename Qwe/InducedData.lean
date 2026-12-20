import Qwe.ReturnLong

namespace Qwe.Rauzy.Return.Induced

structure Key where
  n : Nat
  sign : Bool
  up : Signed.Row
  down : Signed.Row

def Key.U (x : Key) : Cell := ⟨x.n,x.sign,x.up⟩
def Key.V (x : Key) : Cell := ⟨x.n,x.sign,x.down⟩
def Key.N (x : Key) : Cell := ⟨x.n,!x.sign,x.down⟩

abbrev Pairs := List (Key × Key)

def D : Pairs → Row
  | [] => []
  | (b,c)::ps => c.U :: b.U :: D ps

def E : Pairs → Row
  | [] => []
  | (b,c)::ps => b.V :: c.V :: E ps

def rest (o : Option Key) : Row := match o with
  | none => []
  | some z => [z.U]

def endV (x a : Key) (o : Option Key) : Row := match o with
  | none => [x.N,a.V]
  | some z => [z.V,a.V,x.N]

def body (x a : Key) (o : Option Key) : Pairs → Row
  | [] => endV x a o
  | (b,c)::ps => b.V::a.V::body x c o ps

/-- §12, equation (pathstart). ps contains (b₁,c₁), …, (bₘ,cₘ).
There is no further letter for odd k. For even k, o is the final bᵣ. -/
def start (x a t y : Key) (o : Option Key) (ps : Pairs) : State :=
  (x.U::a.U::t.U::(D ps ++ y.U::rest o),
   y.N::(body x a o ps ++ [t.N]))

def Solution (K : Nat) :=
  ∀ (x a t y b c : Key) (o : Option Key) (ps : Pairs),
    let s := start x a t y o ((b,c)::ps)
    Valid s →
    ∃ z, VisibleP z ∧ Cost (K*s.1.length) s z ∧ Cost (K*s.1.length) z s

end Qwe.Rauzy.Return.Induced
