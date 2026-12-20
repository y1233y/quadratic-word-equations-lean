import Qwe.Anchors

/-! The list of all input symbols and the number of constant occurrences in §4. -/
namespace Qwe.Dual

def symbols (s : System) := s.flatMap (fun e => e.1 ++ e.2)

def constants (s : System) :=
  ((symbols s).filter (fun a => match a with | .con _ => true | _ => false)).length

end Qwe.Dual
