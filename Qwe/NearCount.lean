import Qwe.NearNormal
import Qwe.NearClique
import Qwe.CutPath
/-! Representatives on a fixed reduced frame. The counting argument
uses no upper bound on the size or on the number of the full paths. -/
namespace Qwe.Rauzy.Near
open Diagram Marked Chains.Distribution Markers
variable {F : Frame} {s root : State} {z : Bool} {u : Row} {p : Point} {a b k : Nat}

theorem normal_pool (r : Regular F) (z : Bool) (u : Row) (p : Point) :
    ∃ pool : List State, pool.length = F.points.length ∧
      ∀ s, Model F z u p s → s ∈ pool := by
  classical
  let hit := fun x s => Proper s ∧ blank s = normal z u ∧
    ∃ m, Displays F m s ∧ (z = true → initial m F.root s.1 = p) ∧ pin m z = x
  let pick := fun x => if h : ∃ s, hit x s then Classical.choose h else ([],[])
  refine ⟨F.points.map pick,List.length_map _,?_⟩
  rintro s ⟨v,e,m,d,h⟩
  have some : ∃ t, hit (pin m z) t := ⟨s,v,e,m,d,h,rfl⟩
  have get : hit (pin m z) (pick (pin m z)) := by
    simp only [pick,dite_eq_left some]; exact Classical.choose_spec some
  obtain ⟨v',e',n,g,h',pin'⟩ := get
  exact List.mem_map.mpr ⟨_,pin_mem v d r e,normal_unique r v' g d e' e
    (fun hz => (h' hz).trans (h hz).symm) pin'⟩

theorem normal_both (r : Regular F) (word : Bool → Row) (p : Point) :
    ∃ pool : List State, pool.length = 2 * F.points.length ∧
      ∀ z s, Model F z (word z) p s → s ∈ pool := by
  obtain ⟨u,h,a⟩ := normal_pool r false (word false) p
  obtain ⟨v,l,b⟩ := normal_pool r true (word true) p
  refine ⟨u ++ v,by rw [List.length_append,h,l]; omega,?_⟩
  rintro (_|_) s m
  · exact List.mem_append_left _ (a s m)
  exact List.mem_append_right _ (b s m)

def Fits (s : State) (L : List Nat) (A : Lists) :=
  Clean (names s.1) A ∧ (ids (names s.1) A).Perm L

/-- Put all markers on A, in the order supplied by the fixed
diagram, with positive direction. A has the canonical name zero. -/
def onA (L : List Nat) : Lists := fun i =>
  if i = 0 then L.map (fun j => (j,false)) else []

theorem fit_A (v : Proper s) (h : blank s = normal z u) {L : List Nat} (nd : L.Nodup) :
    Fits s L (onA L) := by
  have form : ∃ ns, names s.1 = 0::ns := by
    have e := congrArg (fun q : State => names q.1) h
    simp only [blank,names,List.map_map,Function.comp_def,blankCell,normal,List.map_cons,A] at e
    exact ⟨_,e⟩
  obtain ⟨ns,e⟩ := form
  have fresh := (List.nodup_cons.mp (e ▸ v.1.1 : (0::ns).Nodup)).1
  have empty (l : List Nat) (away : 0 ∉ l) : l.flatMap (onA L) = [] := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨ne,no⟩ := not_or.mp (mt List.mem_cons.mpr away)
      rw [List.flatMap_cons,ih no]
      simp [onA,Ne.symm ne]
  have eq : ids (names s.1) (onA L) = L := by
    rw [ids,e,List.flatMap_cons,empty ns fresh]
    simp [onA,Function.comp_def]
  refine ⟨⟨?_,eq.symm ▸ nd⟩,List.Perm.of_eq eq⟩
  intro i absent
  have diff : i ≠ 0 := by rintro rfl; exact absent (e.symm ▸ List.mem_cons_self)
  simp [onA,diff]

/-- The two normalization obligations only concern the cleared states.
The outgoing and incoming marker lists may differ. The list matching
clause is needed solely at the two final normal forms. -/
structure Collection (root : State) (k : Nat) where
  M : Kit
  L : List Nat
  word : Bool → Row
  anchor : Point
  regular : Regular (Cuts.core (frame root))
  collect : ∀ {s i j}, Region root s → Context s i j → Ordered s →
    (Reduced s → Clique s i j) →
    ∃ z t X Y, Model (Cuts.core (frame root)) z (word z) anchor t ∧
      Fits t L X ∧ Fits t L Y ∧
      Cost (k * root.1.length) s (Cuts.expand M t X) ∧
      Cost (k * root.1.length) (Cuts.expand M t Y) s
  adjust : ∀ {t z X Y}, Model (Cuts.core (frame root)) z (word z) anchor t →
    Fits t L X → Fits t L Y →
    Cost (k * root.1.length) (Cuts.expand M t X) (Cuts.expand M t Y)

def Collect (k : Nat) :=
  ∀ root, Start root → 6 ≤ mu root → Nonempty (Collection root k)

theorem core_size (v : Proper root) :
    (Cuts.core (frame root)).points.length ≤ 2 * root.1.length := by
  have le := List.length_filter_le (freePoint (frame root)) (frame root).points
  rw [(frame_ok v.1 v.2.1).2.1] at le
  simpa only [Cuts.core,Frame.points,List.length_map] using le

theorem select_lists (M : Kit) (L : List Nat) (pool : List State) :
    ∃ out : List State, out.length = pool.length ∧
      ∀ t ∈ pool, ∀ X, Fits t L X → ∃ Y, Fits t L Y ∧ Cuts.expand M t Y ∈ out := by
  classical
  let f := fun t => if h : ∃ Y, Fits t L Y then Classical.choose h else fun _ => []
  exact ⟨pool.map (fun t => Cuts.expand M t (f t)),List.length_map _,
    fun t ht X hx => ⟨f t,by
      have h : ∃ Y, Fits t L Y := ⟨X,hx⟩
      simp only [f,dite_eq_left h]; exact Classical.choose_spec h,
      List.mem_map.mpr ⟨_,ht,rfl⟩⟩⟩

/-- Lemma 20 from collection and adjustment on the normal forms.
The pool itself has at most 4 n states. -/
theorem representatives {le : a ≤ b} (budget : fiveCost + 12 + prepCost a ≤ b)
    (all : Collect k) : (geometry a b le).Representatives (prepCost a + k + k + 4) := by
  intro root start hi
  obtain ⟨c⟩ := all root start hi
  obtain ⟨pool,size,hit⟩ := normal_both c.regular c.word c.anchor
  obtain ⟨out,num,hout⟩ := select_lists c.M c.L pool
  have bound : out.length ≤ 4 * root.1.length := by
    rw [num,size]; have := core_size start.1; omega
  refine ⟨out,Nat.le_trans bound (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro s reg x y
  obtain ⟨v,i,j,rv,ctx,toV,fromV⟩ := prepare budget hi reg x y
  obtain ⟨z,t,X,Y,m,hx,hy,go,back⟩ := c.collect rv ctx
    (ordered ctx.ok ctx.hi ctx.far ctx.cl) ctx.clique
  obtain ⟨W,hw,mem⟩ := hout t (hit z t m) X hx
  have forward := (toV.trans go).trans (c.adjust m hx hw)
  have reverse := (c.adjust m hw hy).trans (back.trans fromV)
  exact ⟨_,mem,forward.mono (by simp only [Nat.add_mul]; omega),
    reverse.mono (by simp only [Nat.add_mul]; omega)⟩

end Qwe.Rauzy.Near
