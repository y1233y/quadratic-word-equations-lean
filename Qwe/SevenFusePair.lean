import Qwe.SevenFuseRow
import Qwe.SevenAlign
import Qwe.SevenReads

/-! The spliced frame and expansion are independent of the state
displayed on the original frame. The only choice is which noninitial
pair to remove and how to orient and name it. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram Parity Select

variable {F G H : Frame} {D D' : Expansion} {x y : Point} {i : Nat}
  {m n : Place} {s t : State} {l r : Tag}

/-- The two affected edges are spliced separately in the two matchings.
Only the four incident directed words enter the two nontrivial blocks. -/
structure Cut (F : Frame) (x y : Point) (i : Nat) (G : Frame) (D : Expansion) : Prop where
  spec : ∃ a b c d g h j k u v,
    Splice F.top x y a b g h u ∧ Splice F.bottom x y c d j k v ∧
    G = ⟨F.root,cutEdges false a b u,cutEdges true c d v⟩ ∧
    D = table (block i g h) (block i j k)

theorem Cut.regular (p : Cut F x y i G D) (reg : Regular F) : Regular G := by
  obtain ⟨a,b,c,d,g,h,j,k,u,v,up,dn,rfl,_⟩ := p.spec
  have h := up.regular dn reg (slot false false) (slot true false)
  have eq (s : Bool) (a b : Point) (u : List Arc) :
      (cutEdges s a b u).map Prod.fst = (both a b (slot s false) ++ u).map Prod.fst := by
    simp [cutEdges,List.map_map,Function.comp_def,arc]
  constructor
  · exact (eq ..).symm ▸ h.top
  · exact (eq ..).symm ▸ h.bottom
  · simp only [eq]; exact h.shared

theorem Cut.unique (p : Cut F x y i G D) (q : Cut F x y i H D') (reg : Regular F) :
    D = D' ∧ G.root = H.root ∧ G.top.Perm H.top ∧ G.bottom.Perm H.bottom := by
  obtain ⟨a,b,c,d,g,h,j,k,u,v,up,dn,rfl,rfl⟩ := p.spec
  obtain ⟨a',b',c',d',g',h',j',k',u',v',up',dn',rfl,rfl⟩ := q.spec
  obtain ⟨rfl,rfl,rfl,rfl,one⟩ := up.unique up' reg.top
  obtain ⟨rfl,rfl,rfl,rfl,two⟩ := dn.unique dn' reg.bottom
  exact ⟨rfl,rfl,(one.map arc).append_left _,(two.map arc).append_left _⟩

theorem Cut.transport (p : Cut F x y i G D) (q : Cut F x y i H D') (reg : Regular F)
    (d : Displays H m s) : D = D' ∧ Displays G m s := by
  obtain ⟨e,root,a,b⟩ := p.unique q reg
  refine ⟨e,?_,?_,?_⟩
  · rw [root]; exact d.meet
  · rw [root]; exact d.top.trans a.symm
  · rw [root]; exact d.bottom.trans b.symm

/-- The single-state operation also works before the tails are cleared. -/
theorem project (v : Proper s) (d : Displays F m s) (u : Parity.Unique l r s)
    (o : Other s i) :
    ∃ t G D, Cut F (m i false) (m i true) i G D ∧ Displays G m t ∧
      Parity.Unique (tag l) (tag r) t ∧ (names s.1).Perm (i :: names t.1) ∧
      blank (restrictTo (fun x => x != i) s) = blank t ∧ expandState D t = s := by
  obtain ⟨w,a,b,g,h,up,p⟩ := cut_row false v.1.1 u.1 o.1 o.2.1 d.top
  obtain ⟨z,c,e,j,k,dn,q⟩ := cut_row true (v.1.2.nodup v.1.1) u.2
    (v.1.2.mem_iff.mp o.1) o.2.2 d.bottom
  let G : Frame := ⟨F.root,cutEdges false a b up,cutEdges true c e dn⟩
  let D := table (block i g h) (block i j k)
  refine ⟨(w,z),G,D,⟨a,b,c,e,g,h,j,k,up,dn,p.old,q.old,rfl,rfl⟩,
    ⟨p.head.trans (d.meet.trans q.head.symm),p.new,q.new⟩,⟨p.nd,q.nd⟩,p.support,
    Prod.ext p.bare q.bare,Prod.ext ?_ ?_⟩
  · exact p.restore _ _ rfl
  · exact q.restore _ _ rfl

theorem project_clear (v : Proper s) (d : Displays F m s) (u : Parity.Unique l r s)
    (a : Cuttable s i) :
    ∃ t G D, Cut F (m i false) (m i true) i G D ∧ Displays G m t ∧
      Parity.Unique (tag l) (tag r) t ∧ (names s.1).Perm (i :: names t.1) ∧
      Proper t ∧ ClearBase t ∧ expandState D t = s := by
  obtain ⟨t,G,D,h,e,ns,perm,b,eq⟩ := project v d u (a.other v)
  obtain ⟨w,p,vw,c,pw⟩ := a
  obtain ⟨vt,ct⟩ := ClearBase.of_erase v.1 p pw vw c b
  exact ⟨t,G,D,h,e,ns,perm,vt,ct,eq⟩

theorem same_pair (c : PairOn l r s t) (reg : Regular F)
    (ds : Displays F m s) (dt : Displays F n t) (a : Cuttable s i) (b : Cuttable t i)
    (namesEq : (names s.1).Perm (names t.1)) (atPair : n i = m i) :
    ∃ u v D, u.1.length + 1 = s.1.length ∧ ClearBase u ∧ ClearBase v ∧
      Reduction D (tag l) (tag r) u v ∧ expandState D u = s ∧ expandState D v = t ∧
      ∃ G, Cut F (m i false) (m i true) i G D ∧ Regular G ∧ Displays G m u ∧ Displays G n v := by
  obtain ⟨u,G,D,p,du,nu,pu,vu,cu,eu⟩ := project_clear c.first ds c.left a
  obtain ⟨v,H,D',q,dv,nv,pv,vv,cv,ev⟩ := project_clear c.second dt c.right b
  rw [atPair] at q
  obtain ⟨rfl,disp⟩ := p.transport q reg dv
  have both : PairOn (tag l) (tag r) u v :=
    ⟨vu,vv,stable c.stable,stable c.stable',nu,nv,⟨_,_,_,p.regular reg,du,disp⟩⟩
  have perm := (pu.symm.trans (namesEq.trans pv)).cons_inv
  exact ⟨u,v,_,by simpa [names] using pu.length_eq.symm,cu,cv,
    both.reduction_any D perm,eu,ev,G,p,p.regular reg,du,disp⟩

end Qwe.Rauzy.Seven.Fuse
