import Qwe.PaperPointPaths
import Qwe.PaperExchange
import Qwe.EquivalentExpand

/-! Interpreting the local directed paths in the exchange graphs.
Both ends use the same labelled frame and the same gap expansion.
The endpoint identification fixes all gap words. -/
namespace Qwe.Rauzy.Diagram.Numbered
open Qwe.PaperExchange

def Liftable (c : Board) (w v : Nat) : Prop :=
  ∀ {F : Frame} {e : Point → Nat} {s t : State} {m n : Place} {a : Expansion},
    Labeling F e → Fits F e c → Trace.Good F m s → Trace.Good F n t →
    Coordinates F e m s true w → Coordinates F e n t true v →
    Valid (expandState a s) → Valid (expandState a t) →
    ∃ as bs z, Rauzy.Path s as z ∧ Equivalent z t ∧
      Rauzy.Path (expandState a s) bs (expandState a z) ∧
      Equivalent (expandState a z) (expandState a t) ∧ runs bs = runs as

theorem lifted {c : Board} {w v : Nat} (path : PaperExchange.Path c w v) :
    Liftable c w v := by
  intro F e s t m n a r fit d u p q big big'
  obtain ⟨as,z,walk,eq⟩ := join r fit d u p q path
  obtain ⟨bs,out,cost,_,_⟩ := walk.lift a big
  exact ⟨as,bs,z,walk,eq,out,eq.expand (walk.valid d.v) (out.valid big) big',cost⟩

theorem clear_five {g : Five} {i : Nat} (table : g ∈ small) (v : g.Valid i) :
    ∃ j, g.Valid j ∧ clear g.c [j] = true ∧
      Liftable g.c (g.state i) (g.state j) ∧ Liftable g.c (g.state j) (g.state i) := by
  obtain ⟨j,u,h,p,q⟩ := finiteCheck23.1.1 g table i v
  exact ⟨j,u,h,lifted p,lifted q⟩

/-- Every exchange edge, including those used for six and seven
names, supplies a lift in each direction on its common five-name frame. -/
theorem exchange_edge {c : Board} {u v : Pairs} (edge : Adj c u v) :
    ∃ e ∈ u, ∃ f ∈ v, u.erase e = v.erase f ∧
      let view := fiveView c (u.erase e)
      ∃ g ∈ small, view.1 = g.k ∧
        Liftable g.c (g.state (localEdge view.2 e)) (g.state (localEdge view.2 f)) ∧
        Liftable g.c (g.state (localEdge view.2 f)) (g.state (localEdge view.2 e)) := by
  obtain ⟨a,ma,b,mb,del,g,mem,k,fwd,bwd⟩ := corresponding_paths edge
  exact ⟨a,ma,b,mb,del,g,mem,k,lifted fwd,lifted bwd⟩

end Qwe.Rauzy.Diagram.Numbered
