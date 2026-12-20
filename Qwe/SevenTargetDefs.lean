import Qwe.SevenCheck

/-! Choose the same root pair in either of the two parity classes. -/
namespace Qwe.Rauzy.Seven

def rootRow : Bool → Local.Row
  | false => [6,-7,-4,3,2,-5,1]
  | true  => [6,-7,4,-3,2,-5,1]

def sixRow : Bool → Local.Row
  | false => [6,-4,3,2,-5,1]
  | true  => [6,4,-3,2,-5,1]

end Qwe.Rauzy.Seven
