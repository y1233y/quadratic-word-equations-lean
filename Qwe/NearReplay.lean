import Qwe.ReplayMoves
import Qwe.NearSeed
import Qwe.NearRapid

/-! Check directed walks on the four tagged variables. We keep the
full gap word in each cell while deciding legality and endpoint equality. -/
namespace Qwe.Rauzy.Near.Replay
open Markers
variable {x y : Cell} {u v w : Row} {s t : State} {b : Bool} {bs : List Bool}

def first (s : State) (b : Bool) := (head s b).head?.map (fun x => (x.name,x.sign))

def check (s : State) (v w : List Bool) (b : Bool) (i : Nat) (f : Bool) (j : Nat) (g : Bool) : Bool :=
  match play s v with
  | none => false
  | some t => v.length ≤ 31 && w.length ≤ 31 && first t b == some (i,f) &&
    first t (!b) == some (j,g) && (step t b).bind (fun z => play z w) == some s

theorem checked {v w : List Bool} {i j : Nat} {f g : Bool} {d : Expansion}
    (valid : Valid (expandState d s)) (h : check s v w b i f j g = true) :
    Rapid (expandState d s) i f j g := by
  unfold check at h
  split at h
  · contradiction
  next t e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,first,Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨⟨up,dn⟩,x,a,hx⟩,y,c,hy⟩,u,m,r⟩ := h
    obtain ⟨p,hp⟩ := List.head?_eq_some_iff.mp a
    obtain ⟨q,hq⟩ := List.head?_eq_some_iff.mp c
    obtain ⟨_,p,l⟩ := path e
    obtain ⟨_,q,k⟩ := path r
    exact rapid_expand valid ⟨_,_,_,_,_,p,legal m,q,⟨_,_,_,_,hp,hq,(Prod.mk.inj hx).1,
      (Prod.mk.inj hx).2,(Prod.mk.inj hy).1,(Prod.mk.inj hy).2⟩,by omega,by omega⟩

end Qwe.Rauzy.Near.Replay
