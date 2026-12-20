import Qwe.PaperMarkerFive

/-! §14.1. Retain the first variable of each of the four chains
and split one by a new first marker. In a negative chain the other
variables precede the retained occurrence in the bottom row, so they
go in the preceding gap. -/
namespace Qwe.Rauzy.Near.Five
open Diagram Marked Markers Chains Chains.Distribution Shuffle

variable {s : State} {X : Lists} {M : Kit} {p : Token} {i k : Nat} {e : Expansion}

def push (X : Lists) (k : Nat) (p : Token) := setL X k (p :: X k)
def firstName (i : Nat) : Markers.Word → Nat
  | [] => 2*i
  | p::_ => 2*p.1+1

def marker (M : Kit) (b : Bool) (p : Token) := directed (if b then M.bottom else M.top) p
def after (M : Kit) (b : Bool) (i : Nat) (g : Signed.Row) : Markers.Word → Contents
  | [] => ⟨g,[]⟩
  | p::w => ⟨marker M b p, chain false (atoms b (w.map (link M.top M.bottom))) ⟨2*i,false,[]⟩ g⟩
def before (M : Kit) (i : Nat) : Markers.Word → Row
  | [] => []
  | p::w => chain true (atoms true (w.map (link M.top M.bottom))) ⟨2*i,false,[]⟩
      (Signed.bar (marker M true p))

def lead (n : Nat) (sign : Bool) (g : Contents) : Row := ⟨n,sign,g.first⟩ :: g.hidden
def read (M : Kit) (b : Bool) (i : Nat) (sg : Bool) (g : Signed.Row) (w : Markers.Word) : Row :=
  chain sg (atoms b (w.map (link M.top M.bottom))) ⟨2*i,false,[]⟩ g

theorem pos (M : Kit) (b : Bool) (i : Nat) (g : Signed.Row) (w : Markers.Word) :
    read M b i false g w = lead (firstName i w) false (after M b i g w) := by
  cases b <;> cases w <;> simp [after,read,chain,atoms,lead,firstName,project,link,marker]

theorem neg (M : Kit) (i : Nat) (g : Signed.Row) (w : Markers.Word) :
    read M true i true g w = before M i w ++ [⟨firstName i w,true,g⟩] := by
  cases w <;> rfl

theorem pos_push (M : Kit) (b : Bool) (i : Nat) (g : Signed.Row) (w : Markers.Word) (p : Token) :
    read M b i false g (p::w) = ⟨2*p.1+1,false,marker M b p⟩ :: read M b i false g w := by cases b <;> simp [read,chain,atoms,project,link,marker]

theorem neg_push (M : Kit) (i : Nat) (g : Signed.Row) (w : Markers.Word) (p : Token) :
    read M true i true g (p::w) =
      read M true i true (Signed.bar (marker M true p)) w ++ [⟨2*p.1+1,true,g⟩] := rfl

def old (e : Expansion) (b : Bool) (i : Nat) :=
  e.fill (stamp b ⟨i,false,[]⟩).gap
def tail (e : Expansion) (M : Kit) (X : Lists) (b : Bool) (i : Nat) :=
  (old e b i).hidden.flatMap ((deck X M.top M.bottom).read b)
def sectionOf (e : Expansion) (M : Kit) (X : Lists) (b : Bool) (i : Nat) (sg : Bool) (w : Markers.Word) :=
  read M b i sg (old e b i).first w ++ tail e M X b i

private theorem within (v : Valid (expandState e seed)) (k : Nat) (m : k ∈ [0,2,3])
    (M : Kit) (X : Lists) (p : Token) (b : Bool) (i : Nat) (sg : Bool)
    (hit : stamp b ⟨i,sg,[]⟩ ∈ side seed b) :
    (enlarge e (stamp b ⟨i,sg,[]⟩)).flatMap
      ((deck (push X k p) M.top M.bottom).read b) =
      sectionOf e M X b i sg (push X k p i) := by
  have nd : (names (expandRow e (side seed b))).Nodup := by
    cases b; exact v.1; exact v.2.nodup v.1
  have hk : k ∈ names (side seed b) := by
    cases b <;> simp [side,seed,names,stamp,A,B₀,B₁,C₀,C₁,D] at m ⊢ <;> grind
  have eq : tail e M (push X k p) b i = tail e M X b i := by
    unfold tail
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro y hy
    have ne : y.name ≠ k := fun h => Lift.hidden_free nd hit (y := y) hy (h ▸ hk)
    simp [Deck.read,deck,push,ne]
  unfold sectionOf
  rw [←eq]
  rfl

def layout (e : Expansion) (M : Kit) (X : Lists) (k : Nat) (p : Token) : State :=
  let line (b : Bool) (i : Nat) (s : Bool) := sectionOf e M X b i s (push X k p i)
  (line false 0 false ++ (line false 2 false ++ (line false 3 false ++ line false 4 false)),
   line true 4 false ++ (line true 2 true ++ (line true 3 true ++ line true 0 false)))

theorem layout_eq (v : Valid (expandState e seed)) (m : k ∈ [0,2,3])
    (M : Kit) (X : Lists) (p : Token) :
    Cuts.expand M (expandState e seed) (push X k p) = layout e M X k p := by
  have a (i : Nat) (mi : i ∈ [0,2,3,4]) :=
    within v k m M X p false i false (by
      simp [side,seed,A,B₀,C₀,D] at mi ⊢; grind)
  have b (i : Nat) (mi : i = 4 ∨ i = 0) :=
    within v k m M X p true i false (by simp [side,seed,A,D]; grind)
  have c (i : Nat) (mi : i = 2 ∨ i = 3) :=
    within v k m M X p true i true (by simp [side,seed,B₁,C₁]; grind)
  simp only [Cuts.expand,Deck.expand,Chains.expand,expandState,seed,A,B₀,B₁,C₀,C₁,D,
    List.map_cons,List.map_nil,expandRow_cons,List.flatMap_append,a 0 (by decide),
    a 2 (by decide),a 3 (by decide),a 4 (by decide),b 4 (by simp),b 0 (by simp),
    c 2 (by simp),c 3 (by simp),show expandRow e [] = [] from rfl,
    List.append_nil,layout]

def chosen (X : Lists) (p : Token) (i : Nat) :=
  if i = 1 then 2*p.1+1 else firstName i (X i)

def addTail (g : Contents) (u : Row) := (⟨g.first,g.hidden ++ u⟩ : Contents)

def table (e : Expansion) (M : Kit) (X : Lists) (p : Token) : Nat → Contents
  | 0 => addTail (after M false 0 (old e false 0).first (X 0)) (tail e M X false 0)
  | 1 => ⟨marker M false p,[]⟩
  | 2 => addTail (after M false 2 (old e false 2).first (X 2)) (tail e M X false 2)
  | 3 => addTail (after M false 3 (old e false 3).first (X 3)) (tail e M X false 3)
  | 4 => addTail (after M false 4 (old e false 4).first (X 4)) (tail e M X false 4)
  | 5 => addTail (after M true 0 (old e true 0).first (X 0)) (tail e M X true 0)
  | 6 => ⟨marker M true p,[]⟩
  | 7 => ⟨(old e true 2).first,tail e M X true 2 ++ before M 3 (X 3)⟩
  | 8 => ⟨(old e true 3).first,tail e M X true 3⟩
  | 9 => addTail (after M true 4 (old e true 4).first (X 4))
          (tail e M X true 4 ++ before M 2 (X 2))
  | _ => ⟨[],[]⟩

def load (e : Expansion) (M : Kit) (X : Lists) (p : Token) (s : State) :=
  actual (chosen X p) (Expansion.labels (table e M X p)) s

private theorem flip_marker (M : Kit) (b : Bool) (p : Token) :
    marker M b (p.1,!p.2) = Signed.bar (marker M b p) := directed_flip _ _

private theorem fill (f : Nat → Contents) (i : Nat) :
    (Expansion.labels f).fill (tag i false) = f i := rfl
private theorem revfill (f : Nat → Contents) (i : Nat) :
    (Expansion.labels f).fill (tag i true) = (f i).rev := rfl

set_option maxHeartbeats 3000000 in
theorem loaded (e : Expansion) (M : Kit) (X : Lists) (p : Token) :
    load e M X p (onA false) = layout e M X 0 p ∧
    load e M X p onB = layout e M X 2 p ∧
    load e M X p onC = layout e M X 3 p ∧
    load e M X p (onA true) = layout e M X 0 (p.1,!p.2) := by
  simp [load,actual,expandState,expandRow,rename,onA,onB,onC,paint,cell,chosen,
    enlarge,fill,revfill,table,addTail,Contents.rev,Contents.invert,
    layout,sectionOf,push,flip_marker,pos_push,neg_push]
  simp [pos,neg,lead]

theorem lift_exchange (frm : MarkerFrame s) (v : Proper s) (M : Kit) (hk : k = 2 ∨ k = 3)
    (x : Clean (names s.1) (push X k p)) (y : Clean (names s.1) (push X 0 p)) :
    Cost 33 (Cuts.expand M s (push X k p)) (Cuts.expand M s (push X 0 p)) ∧
    Cost 33 (Cuts.expand M s (push X 0 p)) (Cuts.expand M s (push X k p)) := by
  obtain ⟨e,rfl⟩ := frm.expand_seed v
  have a := Deck.valid _ v.1 (Unique.disjoint M.top M.bottom x.2 v.1.1)
  have b := Deck.valid _ v.1 (Unique.disjoint M.top M.bottom y.2 v.1.1)
  change Valid (Cuts.expand M _ (push X k p)) at a
  change Valid (Cuts.expand M _ (push X 0 p)) at b
  obtain ⟨fa,fb,fc,_⟩ := loaded e M X p
  rw [layout_eq v.1 (by decide : 0 ∈ [0,2,3]),←fa] at b ⊢
  rcases hk with rfl|rfl
  · rw [layout_eq v.1 (by decide : 2 ∈ [0,2,3]),←fb] at a ⊢
    exact ⟨lift fromB vb (va _) a b,lift toB (va _) vb b a⟩
  rw [layout_eq v.1 (by decide : 3 ∈ [0,2,3]),←fc] at a ⊢
  exact ⟨lift fromC vc (va _) a b,lift toC (va _) vc b a⟩

theorem lift_flip (frm : MarkerFrame s) (v : Proper s) (M : Kit)
    (x : Clean (names s.1) (push X 0 p)) (y : Clean (names s.1) (push X 0 (p.1,!p.2))) :
    Cost 33 (Cuts.expand M s (push X 0 p)) (Cuts.expand M s (push X 0 (p.1,!p.2))) := by
  obtain ⟨e,rfl⟩ := frm.expand_seed v
  have a := Deck.valid _ v.1 (Unique.disjoint M.top M.bottom x.2 v.1.1)
  have b := Deck.valid _ v.1 (Unique.disjoint M.top M.bottom y.2 v.1.1)
  change Valid (Cuts.expand M _ (push X 0 p)) at a
  change Valid (Cuts.expand M _ (push X 0 (p.1,!p.2))) at b
  obtain ⟨fa,_,_,ft⟩ := loaded e M X p
  rw [layout_eq v.1 (by decide : 0 ∈ [0,2,3]),←fa] at a
  rw [layout_eq v.1 (by decide : 0 ∈ [0,2,3]),←ft] at b
  rw [layout_eq v.1 (by decide : 0 ∈ [0,2,3]),←fa,
    layout_eq v.1 (by decide : 0 ∈ [0,2,3]),←ft]
  exact lift flip (va _) (va _) a b

end Qwe.Rauzy.Near.Five
