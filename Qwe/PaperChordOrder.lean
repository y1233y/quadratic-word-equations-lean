import Qwe.PaperChordBands
import Qwe.PaperChordExchange
import Qwe.NearClique
import Qwe.PaperNoParallel

/-! §14.2. The chord proof of the arrangement lemma, including its
use after deletion of parallel edges. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Near Marked
variable {s t : State} {i j x y : Nat}

theorem no_exception (c : Context s i j) (mx : Other s x) (my : Other s y) :
    ¬ Exception s i j x y := by
  rintro ⟨_,_,xy,yx,ord⟩
  have up := c.sh.up
  have dn := c.sh.down
  have ox : OuterPaths s i j x := by unfold OuterPaths; omega
  have oy : OuterPaths s i j y := by unfold OuterPaths; omega
  refine forbidden c mx my ox oy xy ?_ yx
  rintro ⟨⟨_,a⟩,⟨_,b⟩⟩
  omega

/- In the reduced diagram the only negative names are the two
distinguished names. Apply the direction test only to that pair. -/
set_option maxHeartbeats 1500000 in
theorem reduced_pair (c : Context s i j) (two : OnlyBC s i j)
    (mx : Other s x) (my : Other s y)
    (a : ¬Exception s i j x y) (b : ¬Exception s i j y x) :
    RegularPair s (band s i j x) (band s i j y) x y := by
  have mi := c.sh.one.1
  have mj := c.sh.two.1
  have ni := c.sh.minus
  have nj := c.sh.minus'
  have up := c.sh.up
  have down := c.sh.down
  have unique {a b} (u : Other s a) (w : Other s b) :
      (a = b ↔ U s a = U s b) ∧ (a = b ↔ V s a = V s b) :=
    ⟨⟨congrArg _,fun h => Classical.byContradiction fun n => u_ne u.1 w.1 n h⟩,
     ⟨congrArg _,fun h => Classical.byContradiction fun n => v_ne c.ok u.1 w.1 n h⟩⟩
  have ux := unique mx mi
  have vx := unique mx mj
  have uy := unique my mi
  have vy := unique my mj
  have xy := unique mx my
  have px := two x mx.1
  have py := two y my.1
  have dx := directions c.ok c.hi c.far c.cl c.sh mx
  have dy := directions c.ok c.hi c.far c.cl c.sh my
  unfold Exception at a b
  unfold RegularPair lower band
  unfold Select.Neg at *
  grind (branches := 3000)

theorem ordered (v : Proper s) (hi : 6 ≤ mu s) (far : Far s) (cl : Clear s)
    (two : ∀ i j, Shape s i j → OnlyBC s i j) : Ordered s := by
  intro i j sh x y mx my
  have c : Context s i j := ⟨v,hi,far,cl,sh⟩
  exact reduced_pair c (two i j sh) mx my (no_exception c mx my) (no_exception c my mx)

/-- Order for every choice of P. No six-name order table is used. -/
theorem general_order (v : Proper s) (hi : 6 ≤ mu s) (far : Far s) (cl : Clear s) : Ordered s := by
  intro i j sh x y mx my
  have c : Context s i j := ⟨v,hi,far,cl,sh⟩
  exact pair c mx my (no_exception c mx my) (no_exception c my mx)

/-- Pass the chord order and the six seven-name exclusions through
the embedding of the diagram with parallel edges removed. -/
theorem descend {f a b} (c : Context t a b) (e : Emb s t f)
    (v : Proper s) (cl : Clear s) (sh : Shape s i j) : View s i j := by
  have h : Context t (f i) (f j) := ⟨c.ok,c.hi,c.far,c.cl,e.shape v sh⟩
  have ord := general_order c.ok c.hi c.far c.cl
  refine ⟨v,cl,sh,ordered_of_emb v e ord,?_⟩
  intro k x y z mid u w r xy yz bad
  have send {n : Nat} (m : Slot s i j k n) : Slot t (f i) (f j) k (f n) :=
    ⟨e.other m.1,(band_embed e sh m.1).trans m.2⟩
  exact h.triple_of_order ord mid (send u) (send w) (send r) ((e.u u.1.1 w.1.1).mpr xy)
    ((e.u w.1.1 r.1.1).mpr yz) (by
      rw [e.v u.1.1 r.1.1,e.v r.1.1 w.1.1,e.v w.1.1 u.1.1]; exact bad)

theorem clique_of_embedding {f a b} (c : Context t a b) (e : Emb s t f)
    (v : Proper s) (cl : Clear s) (sh : Shape s i j) (r : Reduced s) : Clique s i j :=
  (descend c e v cl sh).clique r

end Qwe.Rauzy.PaperChord
