import Qwe.Basic

namespace Qwe

def put (h : Val) (x : Nat) (z : List Nat) : Val :=
  fun i => if i = x then z else h i

/-- A step with the valuation changes used when following a solution.
Only empty images may be erased. Cancellation and extension require
both images to be nonempty, so an empty leading image takes priority. -/
inductive Good : Val → Eqn → Val → Eqn → Prop where
  | eraseL {h : Val} {x : Nat} {u v : Word} (empty : h x = []) :
      Good h (.var x :: u, v) h (erase x u, erase x v)
  | eraseR {h : Val} {x : Nat} {u v : Word} (empty : h x = []) :
      Good h (u, .var x :: v) h (erase x u, erase x v)
  | cancel {h : Val} {y : Sym} {u v : Word} (nonempty : image h y ≠ []) :
      Good h (y :: u, y :: v) h (u, v)
  | extendL {h : Val} {x : Nat} {y : Sym} {u v : Word} {z : List Nat}
      (hne : y ≠ .var x) (hy : image h y ≠ []) (hx : h x = image h y ++ z) :
      Good h (.var x :: u, y :: v) (put h x z) (.var x :: ext x y u, ext x y v)
  | extendR {h : Val} {x : Nat} {y : Sym} {u v : Word} {z : List Nat}
      (hne : y ≠ .var x) (hy : image h y ≠ []) (hx : h x = image h y ++ z) :
      Good h (y :: u, .var x :: v) (put h x z) (ext x y u, .var x :: ext x y v)

theorem Good.flip {h g : Val} {e f : Eqn} (s : Good h e g f) :
    Good h e.swap g f.swap := by
  cases s with
  | eraseL empty => exact .eraseR empty
  | eraseR empty => exact .eraseL empty
  | cancel nonempty => exact .cancel nonempty
  | extendL a b c => exact .extendR a b c
  | extendR a b c => exact .extendL a b c

end Qwe
