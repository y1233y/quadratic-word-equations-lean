import Qwe.PaperChordRoute
import Qwe.SevenCount

/-! Row colors and actual connected components of the two matchings.
A point in the display occurs once among the top pins and the root,
except that the initial pin is shared by the two heads. -/
namespace Qwe.Rauzy.PaperChord
open Diagram Marked
abbrev Labels := (Point → Prop) → Bool
def paint (F : Frame) (m : Place) (f : Labels) : Ink := fun i b => f (Connected F (m i b))
def origin (F : Frame) (f : Labels) := f (Connected F F.root)
def Aligned (s : State) (p : Ink) (r : Bool) :=
  ∃ a, PathInk p a s.1 r ∧ PathInk p a s.2 r

variable {F : Frame} {s : State} {m : Place} {p : Ink} {r : Bool}
    {z : Point} {c : Point → Bool} {a : Bool} {u : Row} {f g : Labels}

private theorem row_iff :
    PathInk (fun i b => c (m i b)) a u (c z) ↔
    a = c (initial m z u) ∧ Inversion.EqualGaps c (gaps m z u) := by
  induction u generalizing a with
  | nil => simp [PathInk,initial,Inversion.EqualGaps,gaps]
  | cons x u ih =>
    rw [PathInk,ih]
    exact ⟨fun h => ⟨h.1,Inversion.EqualGaps.cons h.2.1 h.2.2⟩,
      fun h => ⟨h.1,h.2.head,h.2.tail⟩⟩

theorem aligned (d : Displays F m s) (f : Labels) : Aligned s (paint F m f) (origin F f) := by
  let c := fun i => f (Connected F i)
  have eq {x y : Point} (h : Connected F x y) : c x = c y :=
    congrArg f ((same_class x y).mpr h)
  exact ⟨c (initial m F.root s.1),
    (row_iff (c := c)).mpr ⟨rfl,fun _ h =>
      eq (.edge (List.mem_append_left _ (d.top.mem_iff.mp h)))⟩,
    (row_iff (c := c)).mpr ⟨congrArg c d.meet,fun _ h =>
      eq (.edge (List.mem_append_right _ (d.bottom.mem_iff.mp h)))⟩⟩

private def addr (m : Place) (z : Point) : Option Pin → Point
  | none => z
  | some (i,b) => m i b
private def keys (u : Row) := (pins u).map some ++ [none]
private def dye (p : Ink) (r : Bool) : Option Pin → Bool
  | none => r
  | some (i,b) => p i b

private theorem has_key {i : Nat} (h : i ∈ names u) (b : Bool) :
    some (i,b) ∈ keys u := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨x,hx,?_⟩))
  cases x.sign <;> cases b <;> simp

private theorem assignment (m : Place) (z : Point) {l : List (Option Pin)}
    (nd : (l.map (addr m z)).Nodup) (v : Option Pin → Bool) :
    ∃ c : Point → Bool, ∀ i ∈ l, c (addr m z i) = v i := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons x l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨c,ok⟩ := ih nd
    refine ⟨fun i => if i = addr m z x then v x else c i,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · simp
    · exact (ite_eq_right (fun e => no (List.mem_map.mpr ⟨y,h,e⟩))).trans (ok _ h)

private theorem distribute {u v : Row} {x y : Cell} (d : Displays F m (x::u,y::v))
    (reg : Regular F) (valid : Valid (x::u,y::v)) (ne : x.name ≠ y.name)
    (h : Aligned (x::u,y::v) p r) :
    ∃ c : Point → Bool, c F.root = r ∧ ∀ i ∈ names (x::u), ∀ b, c (m i b) = p i b := by
  let l := some (x.name,!x.sign) :: keys u
  have keys_eq : keys (x::u) = some (x.name,x.sign) :: l := rfl
  have tags : (keys (x::u)).map (addr m F.root) =
      entry m x :: (gaps m F.root (x::u)).map Prod.fst := by
    rw [show entry m x = initial m F.root (x::u) from rfl,←sources,keys,
      List.map_append,List.map_map]
    rfl
  have nd : (l.map (addr m F.root)).Nodup :=
    (List.cons.inj tags).2.symm ▸ (d.top.map Prod.fst).symm.nodup reg.top
  obtain ⟨c,eq⟩ := assignment m F.root nd (dye p r)
  have mem : y.name ∈ names (x::u) := valid.2.mem_iff.mpr List.mem_cons_self
  have hy := has_key mem y.sign
  rw [keys_eq] at hy
  have hy' := (List.mem_cons.mp hy).resolve_left (by simp [ne.symm])
  have head : c (m x.name x.sign) = p x.name x.sign := by
    obtain ⟨_,hu,hv⟩ := h
    have meet : m x.name x.sign = m y.name y.sign := d.meet
    rw [meet]
    exact (eq _ hy').trans (hv.1.symm.trans hu.1)
  refine ⟨c,eq none (by simp [l,keys]),?_⟩
  intro i hi b
  have key := has_key hi b
  rw [keys_eq] at key
  rcases List.mem_cons.mp key with e|k
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact head
  · exact eq _ k

theorem labels_of_aligned (d : Displays F m s) (reg : Regular F) (v : Proper s)
    (h : Aligned s p r) :
    ∃ f, Chords.Supported (classes F) f ∧ origin F f = r ∧
      ∀ i ∈ names s.1, ∀ b, paint F m f i b = p i b := by
  classical
  obtain ⟨x,y,u,w,hx,hy,ne⟩ := Trace.opposed v.2.1 false
  rcases s with ⟨s,t⟩
  change s = _ at hx
  change t = _ at hy
  subst s t
  obtain ⟨c,z,agree⟩ := distribute d reg v.1 ne h
  obtain ⟨a,up,dn⟩ := h
  have top : PathInk (fun i b => c (m i b)) a (x::u) (c F.root) := by
    rw [z]; exact change up agree
  have bot : PathInk (fun i b => c (m i b)) a (y::w) (c F.root) := by
    rw [z]; exact change dn (fun i m => agree i (v.1.2.mem_iff.mpr m))
  have et : Inversion.EqualGaps c F.top :=
    fun _ m => (row_iff.mp top).2 _ (d.top.mem_iff.mpr m)
  have eb : Inversion.EqualGaps c F.bottom :=
    fun _ m => (row_iff.mp bot).2 _ (d.bottom.mem_iff.mpr m)
  let f : Labels := fun C => decide (C ∈ classes F ∧ ∃ p, C p ∧ c p = true)
  have read (i : Point) (hi : i ∈ F.points) : f (Connected F i) = c i := by
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq,classes_mem _ hi,true_and]
    exact ⟨fun ⟨_,e,t⟩ => (Inversion.invariant et eb e).trans t,fun t => ⟨i,.self _,t⟩⟩
  have root : F.root ∈ F.points := by
    apply (d.top.map Prod.fst).mem_iff.mp
    have all := sources m F.root (x::u)
    have hit : F.root ∈ ends m (x::u) ++ [F.root] := by simp
    rw [ends_cons,List.cons_append] at all hit
    rw [←(List.cons.inj all).2]
    simp
  refine ⟨f,fun C no => by simp [f,no],(read _ root).trans z,?_⟩
  intro i hi b
  exact (read _ (Inversion.pin_points d reg v i hi b)).trans (agree i hi b)

theorem labels_ext (d : Displays F m s) (sf : Chords.Supported (classes F) f)
    (sg : Chords.Supported (classes F) g) (root : origin F f = origin F g)
    (e : ∀ i ∈ names s.1, ∀ b, paint F m f i b = paint F m g i b) : f = g := by
  classical
  funext C
  by_cases hit : C ∈ classes F
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hit)
    rcases Inversion.point_cases d hx with rfl | ⟨i,hi,b,rfl⟩
    · exact root
    · exact e i hi b
  · rw [sf C hit,sg C hit]
end Qwe.Rauzy.PaperChord
