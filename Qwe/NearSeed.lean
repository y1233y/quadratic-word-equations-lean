import Qwe.NearTransport
namespace Qwe.Rauzy.Near
def stamp (b : Bool) (x : Cell) : Cell :=
  {x with gap := [(.con (Projection.label b x.name),false)]}
def seed : State :=
  ([A,B₀,C₀,D].map (stamp false), [D,B₁,C₁,A].map (stamp true))
end Qwe.Rauzy.Near
