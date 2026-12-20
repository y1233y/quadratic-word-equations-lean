import Qwe.PaperReconstructUnique
import Qwe.FinitePrefix

/-! §6.1. The rows with their gaps forgotten agree up to a common
signed renaming exactly when the fixed points are isomorphic. -/
namespace Qwe.Rauzy.Diagram.Reconstruct
open Trace

def edgeMap (f : Point → Point) (w : Pair) : Pair := (f w.1,f w.2)

/-- Permuting the list of points records bijectivity on the finite
supports. Each directed pair in each matching is mapped to its mate. -/
structure Isomorphism (F : Frame) (m : Place) (s : State)
    (H : Frame) (n : Place) (t : State) (f : Point → Point) : Prop where
  bij : (F.points.map f).Perm H.points
  root : f F.root = H.root
  edges : ∀ b, ((endpoints (F.row b)).map (edgeMap f)).Perm (endpoints (H.row b))
  lower : ((auxiliary m F.root s.2).map (edgeMap f)).Perm (auxiliary n H.root t.2)
  head : f (front m F.root s.1) = front n H.root t.1

variable {F H : Frame} {s t : State} {m n : Place} {u v : Row}
  {f : Point → Point} {g : Nat → Nat} {d : Nat → Bool} {z r : Point}

private theorem assign {l : List Pin} {a : Pin → Point} (b : Pin → Point)
    (nd : (l.map a ++ [z]).Nodup) (r : Point) :
    ∃ f : Point → Point, f z = r ∧ ∀ w ∈ l, f (a w) = b w := by
  induction l with
  | nil => exact ⟨fun _ => r,rfl,by simp⟩
  | cons x l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨k,fix,ok⟩ := ih tail
    have ne : z ≠ a x := fun e => out (List.mem_append_right _ (List.mem_singleton.mpr e.symm))
    refine ⟨fun i => if i = a x then b x else k i,by simp [ne,fix],?_⟩
    intro y e
    rcases List.mem_cons.mp e with rfl | hit
    · simp
    · exact (ite_eq_right (fun e => out (List.mem_append_left _ (List.mem_map.mpr ⟨y,hit,e⟩)))).trans
        (ok _ hit)

private theorem pins_of_mem {i : Nat} (h : i ∈ names u) (j : Bool) :
    (i,j) ∈ pins u := by
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
  refine List.mem_flatMap.mpr ⟨c,m,?_⟩
  cases c.sign <;> cases j <;> simp

theorem link (p : Trace.Good F m s) (tgt : Place) (r : Point)
    (meet : initial tgt r s.1 = initial tgt r s.2) :
    ∃ f : Point → Point, f F.root = r ∧ ∀ i ∈ names s.1, ∀ j, f (m i j) = tgt i j := by
  obtain ⟨x,y,u,v,hx,hy,diff⟩ := opposed p.d false
  change s.1 = x::u at hx
  change s.2 = y::v at hy
  have e := p.dis.meet
  have perm := p.v.2
  have nd := (p.dis.top.map Prod.fst).symm.nodup p.reg.top
  rw [hx,hy] at e perm meet
  rw [hx] at nd ⊢
  let l := (x.name,!x.sign) :: pins u
  let read := fun (k : Place) (w : Pin) => k w.1 w.2
  have vals : (l.map (read m) ++ [F.root]).Nodup := by
    rw [show l.map (read m) ++ [F.root] = _ from (List.cons.inj (sources m F.root (x::u))).2]
    exact nd
  obtain ⟨f,fix,ok⟩ := assign (read tgt) vals r
  have hy' : (y.name,y.sign) ∈ l :=
    (List.mem_cons.mp (pins_of_mem (perm.mem_iff.mpr List.mem_cons_self) y.sign)).resolve_left
      (by simp [diff.symm])
  have first : f (entry m x) = entry tgt x := by
    change entry m x = entry m y at e
    change entry tgt x = entry tgt y at meet
    rw [e,meet]
    exact ok _ hy'
  refine ⟨_,fix,?_⟩
  intro i h j
  rcases List.mem_cons.mp (pins_of_mem h j) with k|m
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact first
  · exact ok _ m

private def aligns (f : Point → Point) (m n : Place) (g : Nat → Nat) (d : Nat → Bool) (u : Row) :=
  ∀ i ∈ names u, ∀ j : Bool, f (m i j) = n (g i) (j != d i)

private theorem source (x : Cell)
    (pins : ∀ j : Bool, f (m x.name j) = n (g x.name) (j != d x.name)) :
    f (exit m x) = exit n (paint g d x) := by
  rw [exit,exit,pins]
  change n (g x.name) _ = n (g x.name) (!(x.sign != d x.name))
  cases x.sign <;> cases d x.name <;> rfl

private theorem entrance (fix : f z = r) (h : aligns f m n g d u) :
    f (initial m z u) = initial n r (u.map (paint g d)) := by
  cases u with
  | nil => exact fix
  | cons x u => exact h _ List.mem_cons_self _

private theorem finish (fix : f z = r) (h : aligns f m n g d u) :
    f (front m z u) = front n r (u.map (paint g d)) := by
  cases u with
  | nil => exact fix
  | cons x u => exact source x (h _ List.mem_cons_self)

private theorem gapmap (fix : f z = r) (h : aligns f m n g d u) :
    (endpoints (gaps m z u)).map (edgeMap f) =
      endpoints (gaps n r (u.map (paint g d))) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have k : aligns f m n g d u := fun i m => h i (List.mem_cons_of_mem _ m)
    change (f (exit m x),f (initial m z u)) :: (f (initial m z u),f (exit m x)) ::
      (endpoints (gaps m z u)).map (edgeMap f) =
      (exit n (paint g d x),initial n r (u.map (paint g d))) ::
      (initial n r (u.map (paint g d)),exit n (paint g d x)) ::
      endpoints (gaps n r (u.map (paint g d)))
    rw [source x (h _ List.mem_cons_self),entrance fix k,ih k]

private theorem pairmap (h : aligns f m n g d u) :
    ((pairs m u).map (edgeMap f)).Perm (pairs n (u.map (paint g d))) := by
  induction u with
  | nil => exact .rfl
  | cons x u ih =>
    change ((mates (m x.name false) (m x.name true) ++ pairs m u).map (edgeMap f)).Perm
      (mates (n (g x.name) false) (n (g x.name) true) ++ pairs n (u.map (paint g d)))
    rw [List.map_append]
    apply List.Perm.append _ (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    have k := h x.name List.mem_cons_self
    simp only [List.map_cons,List.map_nil,mates,edgeMap,k]
    cases d x.name
    · exact .rfl
    · exact .swap _ _ []

private theorem auxmap (fix : f z = r) (h : aligns f m n g d u) :
    ((auxiliary m z u).map (edgeMap f)).Perm (auxiliary n r (u.map (paint g d))) := by
  have k : aligns f m n g d u.tail := by
    intro i mi
    apply h
    rw [names,List.map_tail] at mi
    exact List.mem_of_mem_tail mi
  rw [auxiliary,auxiliary,List.map_append,←List.map_tail]
  apply List.Perm.append _ (pairmap k)
  simp only [mates,List.map_cons,List.map_nil,edgeMap,fix,finish fix h]
  exact .rfl


private def empty (p : Pair) : Arc := (p.1,p.2,[])

private def erase (H : Frame) : Frame :=
  ⟨H.root,(endpoints H.top).map empty,(endpoints H.bottom).map empty⟩

private theorem init_nil (m : Place) (z : Point) (u : Row) :
    initial m z (u.map blankCell) = initial m z u := by cases u <;> rfl

private theorem front_nil (m : Place) (z : Point) (u : Row) :
    front m z (u.map blankCell) = front m z u := by cases u <;> rfl

private theorem pairs_nil (m : Place) (u : Row) :
    pairs m (u.map blankCell) = pairs m u := by
  simp [pairs,names,List.map_map,Function.comp_def,blankCell]

private theorem aux_nil (m : Place) (z : Point) (u : Row) :
    auxiliary m z (u.map blankCell) = auxiliary m z u := by
  rw [auxiliary,front_nil,←List.map_tail,pairs_nil]; rfl

private theorem gaps_nil (m : Place) (z : Point) (u : Row) :
    gaps m z (u.map blankCell) = (endpoints (gaps m z u)).map empty := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,init_nil,ih]
    rfl

private theorem erase_good (p : Trace.Good F m s) :
    Trace.Good (erase F) m (blank s) := by
  have src (E : List Arc) : ((endpoints E).map empty).map Prod.fst = E.map Prod.fst := by
    simp [endpoints,empty,List.map_map,Function.comp_def]
  have reg : Regular (erase F) := by
    constructor <;> simp only [erase,src]
    · exact p.reg.top
    · exact p.reg.bottom
    · exact p.reg.shared
  refine ⟨reg,⟨?_,?_,?_⟩,(blank_valid _).mpr p.v,(blank_distinct _).mpr p.d⟩
  · rw [blank,erase]; dsimp only; rw [init_nil,init_nil]; exact p.dis.meet
  · change (gaps m F.root (s.1.map blankCell)).Perm ((endpoints F.top).map empty)
    rw [gaps_nil]; exact (p.dis.top.map _).map _
  · change (gaps m F.root (s.2.map blankCell)).Perm ((endpoints F.bottom).map empty)
    rw [gaps_nil]; exact (p.dis.bottom.map _).map _

private theorem of_equal (p : Trace.Good F m s) (q : Trace.Good H n t)
    (ren : rename g d s = t) : ∃ f, Isomorphism F m s H n t f := by
  subst t
  have meet : initial (pull n g d) H.root s.1 = initial (pull n g d) H.root s.2 := by
    have pullback (u : Row) :
        initial (pull n g d) H.root u = initial n H.root (u.map (paint g d)) := by
      cases u <;> rfl
    rw [pullback,pullback]
    exact q.dis.meet
  obtain ⟨f,fix,hit⟩ := link p _ _ meet
  have top : aligns f m n g d s.1 := hit
  have bot : aligns f m n g d s.2 := fun i h => hit i (p.v.2.mem_iff.mpr h)
  have edges : ∀ b, ((endpoints (F.row b)).map (edgeMap f)).Perm (endpoints (H.row b)) := by
    intro b
    have eq : side (rename g d s) b = (side s b).map (paint g d) := by cases b <;> rfl
    have a : aligns f m n g d (side s b) := by cases b; exact top; exact bot
    have first : ((endpoints (F.row b)).map (edgeMap f)).Perm
        ((endpoints (gaps m F.root (side s b))).map (edgeMap f)) :=
      ((p.dis.row b).symm.map _).map _
    rw [gapmap fix a,←eq] at first
    exact first.trans ((q.dis.row b).map _)
  refine ⟨f,?_,fix,edges,auxmap fix bot,finish fix top⟩
  have mapped := (edges false).map Prod.fst
  simpa [side,Frame.row,Frame.points,endpoints,List.map_map,Function.comp_def,edgeMap] using mapped

theorem of_bare (p : Trace.Good F m s) (q : Trace.Good H n t) (e : Bare s t) :
    ∃ f, Isomorphism F m s H n t f := by
  obtain ⟨g,d,_,_,eq⟩ := e
  obtain ⟨f,a⟩ := of_equal (erase_good p) (erase_good q) eq
  have ed (W : Frame) (b : Bool) : endpoints ((erase W).row b) = endpoints (W.row b) := by
    cases b <;> simp [Frame.row,erase,endpoints,empty,List.map_map,Function.comp_def]
  refine ⟨f,?_,a.root,?_,?_,?_⟩
  · simpa [erase,Frame.points,endpoints,empty,List.map_map,Function.comp_def] using a.bij
  · intro b
    simpa only [ed] using a.edges b
  · simpa only [erase,blank,aux_nil] using a.lower
  · simpa only [erase,blank,front_nil] using a.head


theorem Isomorphism.bare (e : Isomorphism F m s H n t f)
    (p : Trace.Good F m s) (q : Trace.Good H n t) : Bare s t := by
  let mt : Place := fun i j => f (m i j)
  have aligned (u : Row) : aligns f m mt id (fun _ => false) u := by
    intro i _ j
    cases j <;> rfl
  have stop (u : Row) : u.map (paint id (fun _ => false)) = u := by
    have z : paint id (fun _ => false) = id := by
      funext x
      cases x with | mk k b g => cases b <;> rfl
    rw [z]; exact List.map_id _
  have ea (u : Row) : f (initial m F.root u) = initial mt H.root u := by
    have g := entrance e.root (aligned u)
    rw [stop] at g; exact g
  have matchG (b : Bool) :
      (gaps mt H.root ((side s b).map blankCell)).Perm ((endpoints (H.row b)).map empty) := by
    have k := gapmap e.root (aligned (side s b))
    rw [stop] at k
    rw [gaps_nil,←k]
    exact ((((p.dis.row b).map _).map _).trans (e.edges b)).map _
  have q' := erase_good q
  have tr : Trace.Good (erase H) mt (blank s) := by
    refine ⟨q'.reg,⟨?_,matchG false,matchG true⟩,(blank_valid _).mpr p.v,(blank_distinct _).mpr p.d⟩
    change initial mt H.root (s.1.map blankCell) = initial mt H.root (s.2.map blankCell)
    rw [init_nil,init_nil,←ea,←ea,p.dis.meet]
  have aux : (auxiliary mt H.root (s.2.map blankCell)).Perm (auxiliary n H.root (t.2.map blankCell)) := by
    rw [aux_nil,aux_nil]
    have k := auxmap e.root (aligned s.2)
    rw [stop] at k
    exact k.symm.trans e.lower
  have sam := same_partner aux (q'.aux true)
  apply unique tr q' (fun x _ => congrFun sam x)
  change front mt H.root (s.1.map blankCell) = front n H.root (t.1.map blankCell)
  have g := finish e.root (aligned s.1)
  rw [stop] at g
  rw [front_nil,front_nil,←g,e.head]

theorem bare_iff (p : Trace.Good F m s) (q : Trace.Good H n t) :
    Bare s t ↔ ∃ f, Isomorphism F m s H n t f :=
  ⟨of_bare p q,fun ⟨_,e⟩ => e.bare p q⟩

end Qwe.Rauzy.Diagram.Reconstruct
