import Qwe.Rauzy

/-! Read a signed permutation with its gaps as a signed row and reattach
    the untouched suffixes of the selected equation. -/
namespace Qwe.Rauzy

def pack (r : Row) : Signed.Row :=
  r.flatMap fun x => (.var x.name,x.sign) :: x.gap

def unpack (s : State) (m : Signed.Row × Signed.Row) :=
  (pack s.1 ++ m.1,pack s.2 ++ m.2)

@[simp] theorem pack_nil : pack [] = [] := rfl

@[simp] theorem pack_cons (c : Cell) (u : Row) :
    pack (c::u) = (.var c.name,c.sign) :: (c.gap ++ pack u) := rfl

@[simp] theorem pack_append (u v : Row) : pack (u ++ v) = pack u ++ pack v := by
  simp only [pack,List.flatMap_append]

end Qwe.Rauzy
