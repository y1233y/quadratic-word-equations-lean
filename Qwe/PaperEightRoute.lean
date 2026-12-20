import Qwe.PaperExchange
import Qwe.EightPairs

/-!
Project Appendix A.2's eight-name graph onto admissible pairs. We
use only overlaps that also satisfy the compatibility conditions of
EightPairs.Step. A route contains at most three edges to a hub. Each
pair of starting points has a common hub among its certified routes.
-/
namespace Qwe.PaperExchange.Link
open Qwe.Rauzy.EightPairs
abbrev Pair := Qwe.Rauzy.EightPairs.Pair
abbrev Route := Pair × Pair × Pair
abbrev Routes := Nat → List Route

def encode (p : Pair) := p.1 + 16*p.2
def onPair (p : Pair) (i : Nat) := 2*encode p + i

def domain (k : Nat) :=
  ((List.range 16).flatMap fun x => (List.range 16).map fun y => (x,y)).filter
    fun p => decide (Admissible k p)

def linked (g : Overlap.Table) (e f : Pair) :=
  [0,1].any fun i => [0,1].any fun j => g.adj (onPair e i) (onPair f j)

def short (g : Overlap.Table) (e f : Pair) :=
  decide (e = f) || (decide (Qwe.Rauzy.EightPairs.Step g.k e f) && linked g e f)

def valid (g : Overlap.Table) (e : Pair) (r : Route) :=
  let a := r.1
  let b := r.2.1
  let z := r.2.2
  decide (Admissible g.k a ∧ Admissible g.k b ∧ Admissible g.k z) &&
    short g e a && short g a b && short g b z

def inspect (g : Overlap.Table) (R : Routes) :=
  (domain g.k).all fun e =>
    ([0,1].all fun i => g.nodeList.contains (onPair e i)) &&
    (R (encode e)).all (valid g e) &&
    ((domain g.k).all fun f =>
      (R (encode e)).any fun x => (R (encode f)).any fun y => x.2.2 == y.2.2)

/-- An overlap in the actual table, with the two chosen parities. -/
def HasLift (g : Overlap.Table) (e f : Pair) :=
  ∃ i ∈ [0,1], ∃ j ∈ [0,1], Overlap.Common g (onPair e i) (onPair f j)

inductive RoutePath (g : Overlap.Table) : Pair → Pair → Nat → Prop where
  | refl {u} : Admissible g.k u → RoutePath g u u 0
  | one {u v} : Admissible g.k u → Admissible g.k v → Qwe.Rauzy.EightPairs.Step g.k u v →
      HasLift g u v → RoutePath g u v 1
  | join {u v w i j} : RoutePath g u v i → RoutePath g v w j → RoutePath g u w (i+j)

variable {g : Overlap.Table} {R : Routes} {e f : Pair} {r : Route} {k n : Nat}

theorem RoutePath.convert (p : RoutePath g e f n) :
    Qwe.Rauzy.EightPairs.Chain g.k (Admissible g.k) e f n := by
  induction p with
  | refl h => exact .nil h
  | one a b t _ => exact .cons a t (.nil b)
  | join _ _ i j => exact i.append j

theorem RoutePath.reverse (p : RoutePath g e f n) : RoutePath g f e n := by
  induction p with
  | refl h => exact .refl h
  | one a b t h =>
    obtain ⟨x,i,y,j,l⟩ := h
    exact .one b a t.symm ⟨_,j,_,i,Or.symm l⟩
  | join _ _ i j => rw [Nat.add_comm]; exact .join j i

theorem in_domain (h : Admissible k e) : e ∈ domain k := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  exact List.mem_flatMap.mpr ⟨e.1,List.mem_range.mpr (Nat.lt_trans h.2.1 h.2.2.1),
    List.mem_map.mpr ⟨e.2,List.mem_range.mpr h.2.2.1,rfl⟩⟩

theorem present (pass : inspect g R = true) (a : Admissible g.k e)
    {i} (h : i ∈ [0,1]) : onPair e i ∈ g.nodeList :=
  List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp pass e (in_domain a))).1).1 i h)

theorem one_step (cert : g.Certified) (pass : inspect g R = true)
    (a : Admissible g.k e) (b : Admissible g.k f) (h : short g e f = true) :
    ∃ i, i ≤ 1 ∧ RoutePath g e f i := by
  rcases Bool.or_eq_true _ _ |>.mp h with eq | good
  · obtain rfl := of_decide_eq_true eq
    exact ⟨0,by decide,.refl a⟩
  obtain ⟨st,link⟩ := Bool.and_eq_true _ _ |>.mp good
  obtain ⟨i,x,hj⟩ := List.any_eq_true.mp link
  obtain ⟨j,y,ok⟩ := List.any_eq_true.mp hj
  exact ⟨1,Nat.le_refl _,.one a b (of_decide_eq_true st)
    ⟨i,x,j,y,(Overlap.Table.adj_iff cert (present pass a x) (present pass b y)).mp ok⟩⟩

theorem path_to (cert : g.Certified) (pass : inspect g R = true)
    (a : Admissible g.k e) (h : r ∈ R (encode e)) :
    ∃ i, i ≤ 3 ∧ RoutePath g e r.2.2 i := by
  have row := List.all_eq_true.mp pass e (in_domain a)
  have test := List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp row).1).2 _ h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨b,c,d⟩,x⟩,y⟩,z⟩ := test
  obtain ⟨i,l,p⟩ := one_step cert pass a b x
  obtain ⟨j,m,q⟩ := one_step cert pass b c y
  obtain ⟨w,n,s⟩ := one_step cert pass c d z
  exact ⟨i+(j+w),by omega,.join p (.join q s)⟩

theorem from_overlap_table (cert : g.Certified) (pass : inspect g R = true)
    (a : Admissible g.k e) (b : Admissible g.k f) :
    ∃ n, n ≤ 6 ∧ RoutePath g e f n := by
  have row := List.all_eq_true.mp pass e (in_domain a)
  have witness := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp row).2 f (in_domain b)
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp witness
  obtain ⟨y,hy,hit⟩ := List.any_eq_true.mp h
  obtain ⟨i,l,p⟩ := path_to cert pass a hx
  obtain ⟨j,m,q⟩ := path_to cert pass b hy
  rw [beq_iff_eq.mp hit] at p
  exact ⟨i+j,by omega,.join p q.reverse⟩

end Qwe.PaperExchange.Link
