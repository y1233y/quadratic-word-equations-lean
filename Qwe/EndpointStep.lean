import Qwe.EndpointTurns
import Qwe.EndpointShift

/-! One tagged step in each direction. Subtraction concerns the
weights of the original symbols, even if two copies carry distinct tags. -/
namespace Qwe.Endpoint
open Runs

variable {s t f : Pair} {p q : Pads} {w z : List Nat} {i k : Nat} {x y : Letter}
    {u v : Row} {labels : List Sym}

private theorem undo_left (ne : y.1 ≠ .var i) (two : twice ((.var i,k)::u,y::v) i)
    (h : Holds ((.var i,k)::ins i y u,ins i y v) t q z) :
    ∃ p w, Holds ((.var i,k)::u,y::v) t p w := by
  let p := fun a => if a = .var i then block q y ++ q (.var i) else q a
  have keep (a : Sym) (e : a ≠ .var i) : p a = q a := ite_eq_right e
  have perm := (Turn.left ne two).perm
  have ok := h.1.change perm.symm ((twice_perm perm i).mp two) keep
  exact ⟨p,_,(shift ne (by simp [p]) keep ok h.1).mpr h⟩

theorem Turn.undo (move : Turn s f) (h : Holds f t q z) :
    ∃ p w, Holds s t p w := by
  cases move with
  | left ne two => exact undo_left ne two h
  | right ne two =>
    obtain ⟨p,w,g⟩ := undo_left ne ((twice_perm (swap_perm _) _).mp two) h.flip
    exact ⟨p,w,g.flip⟩

theorem Route.realize (route : Route s t) : ∃ p w, Holds s t p w := by
  induction route with
  | nil s =>
    have e (u : Row) : expand (fun _ => []) u = u.map Prod.snd := by
      induction u <;> simp_all [expand]
    exact ⟨fun _ => [],[],⟨fun _ => rfl,fun _ ne => False.elim (ne rfl)⟩,e _,e _⟩
  | cons a _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact a.undo h

def Covers (labels : List Sym) (s : Pair) := (flat s).map Prod.fst ⊆ labels

/-- A legal step joins the tagged and untagged dynamics. -/
def Next (labels : List Sym) (s t : Pair) (p : Pads) (w : List Nat) :=
  ∃ f q z m, Turn s f ∧ Holds f t q z ∧ z.length < w.length ∧
    Bound.Single m (erase s) (erase f) ∧ Subtract labels (wt p) m (wt q)

private theorem consume (h : Holds (x::u,y::v) t p w) (lt : (p y.1).length < (p x.1).length)
    (le : (p x.1).length ≤ w.length) (cov : Covers labels (x::u,y::v)) :
    ∃ i k q z, x = (.var i,k) ∧ y.1 ≠ .var i ∧ twice ((.var i,k)::u,y::v) i ∧
      Holds ((.var i,k)::ins i y u,ins i y v) t q z ∧ z.length < w.length ∧
      ∀ b, Subtract labels (wt p) ⟨b,.var i,y.1⟩ (wt q) := by
  obtain ⟨a,k⟩ := x
  cases a with
  | con c => simp [h.1.1] at lt
  | var i =>
    change (p y.1).length < (p (.var i)).length at lt
    have ne : y.1 ≠ .var i := fun e => by rw [e] at lt; omega
    have two := h.1.2 i (by intro e; simp [e] at lt)
    obtain ⟨r,z,hx,hw⟩ := cut h lt le
    let q := fun a => if a = .var i then r else p a
    have keep (a : Sym) (e : a ≠ .var i) : q a = p a := ite_eq_right e
    have key : q (.var i) = r := ite_eq_left rfl
    have same : block q y = block p y := by simp only [block,keep _ ne]
    have big : p (.var i) = block q y ++ q (.var i) := by rw [same,key]; exact hx
    have clean := h.1.change (Turn.left ne two).perm two keep
    have dec := shift (z := z) (t := t) ne big (fun a e => (keep a e).symm) h.1 clean
    rw [same,←hw] at dec
    refine ⟨i,k,q,z,rfl,ne,two,dec.mp h,?_,?_⟩
    · rw [hw]; simp [block]; omega
    intro b
    refine ⟨cov (by simp [flat]),Nat.succ_pos _,Nat.succ_le_succ (Nat.le_of_lt lt),?_,?_⟩
    · change (q (.var i)).length + 1 = (p (.var i)).length + 1 - ((p y.1).length + 1)
      rw [big,same]; simp only [block,List.length_append,List.length_cons,List.length_nil]; omega
    · intro a e; unfold wt; rw [keep a e]

theorem left_next (h : Holds (x::u,y::v) t p w) (lt : (p y.1).length < (p x.1).length)
    (le : (p x.1).length ≤ w.length) (cov : Covers labels (x::u,y::v)) :
    Next labels (x::u,y::v) t p w := by
  obtain ⟨i,k,q,z,rfl,ne,two,a,b,c⟩ := consume h lt le cov
  exact ⟨_,q,z,_,.left ne two,a,b,Turn.single_left ne two,c false⟩

theorem right_next (h : Holds (x::u,y::v) t p w) (lt : (p x.1).length < (p y.1).length)
    (le : (p y.1).length ≤ w.length) (cov : Covers labels (x::u,y::v)) :
    Next labels (x::u,y::v) t p w := by
  have c' : Covers labels (y::v,x::u) :=
    fun _ hit => cov (((swap_perm (x::u,y::v)).map Prod.fst).mem_iff.mpr hit)
  obtain ⟨i,k,q,z,rfl,ne,two,a,b,c⟩ := consume (x := y) (y := x) h.flip lt le c'
  have two' := (twice_perm (swap_perm _) i).mp two
  exact ⟨_,q,z,_,.right ne two',a.flip,b,Turn.single_right ne two',c true⟩

end Qwe.Endpoint
