import Qwe.PromoteFinite
import Qwe.SevenBases

/-! Six-name intermediate displays for the exchange of two disjoint
pairs. Number the points 0 through 11. For root half-length k the
components are [0,2k) and [2k,12), omitting the latter when k = 6.
Top edges start at the even points and bottom edges at the odd ones.
A forward edge carries its source number as its slot identifier.

Each witness specifies its normalized bottom row, the two endpoint
numbers per name in top orientation, and the two internal names of P.
All display equalities, parities and order tests are checked in Lean. -/
namespace Qwe.Rauzy.SixDisplays
open Diagram Promote Select Parity

def point (i : Nat) : Point := some (i,false)

def next (k i : Nat) : Nat :=
  if i+1 = 2*k then 0 else if i+1 = 12 then 2*k else i+1

def edge (k i : Nat) := both (point i) (point (next k i)) [(.con i,false)]

def frame (k : Nat) : Frame :=
  ⟨point 0,[0,2,4,6,8,10].flatMap (edge k),[1,3,5,7,9,11].flatMap (edge k)⟩

structure Record where
  row : Local.Row
  ends : List (Nat × Nat)
  i : Nat
  j : Nat

def sample : Nat → Bool → Record
  | 2, false => ⟨[6,2,-3,-5,4,1],
      [(7,3),(2,4),(5,11),(10,8),(9,6),(7,1)],3,5⟩
  | 2, true  => ⟨[6,2,-3,-5,4,1],
      [(4,3),(2,7),(6,8),(9,11),(10,5),(4,1)],3,5⟩
  | 3, false => ⟨[6,-4,3,-5,2,1],
      [(6,5),(4,11),(10,8),(9,2),(3,7),(6,1)],4,5⟩
  | 3, true  => ⟨[6,-2,3,-5,4,1],
      [(6,5),(4,2),(3,8),(9,11),(10,7),(6,1)],2,5⟩
  | 4, false => ⟨[6,-3,2,4,-5,1],
      [(8,7),(6,4),(5,2),(3,10),(11,9),(8,1)],3,5⟩
  | 4, true  => ⟨[6,-3,2,4,-5,1],
      [(11,7),(6,4),(5,2),(3,9),(8,10),(11,1)],3,5⟩
  | 5, false => ⟨[6,-3,2,-4,5,1],
      [(10,9),(8,6),(7,2),(3,5),(4,11),(10,1)],3,4⟩
  | 5, true  => ⟨[6,-2,-4,3,5,1],
      [(10,9),(8,2),(3,5),(4,7),(6,11),(10,1)],2,4⟩
  | 6, false => ⟨[6,-2,4,-5,3,1],
      [(7,11),(10,2),(3,8),(9,5),(4,6),(7,1)],2,5⟩
  | 6, true  => ⟨[6,-2,-3,5,4,1],
      [(6,11),(10,2),(3,9),(8,5),(4,7),(6,1)],2,3⟩
  | _,_ => ⟨[],[],0,0⟩

def endNumber (w : Record) (name : Nat) (b : Bool) : Nat :=
  let p := w.ends[name-1]?.getD (0,0)
  if b then p.2 else p.1

def place (k : Nat) (b : Bool) : Place :=
  fun name sign => point (endNumber (sample k b) name sign)

private def cell (w : Record) (k : Nat) (bottom : Bool) (x : Int) : Cell :=
  let sign := decide (x < 0)
  let start := endNumber w x.natAbs (!sign)
  let back := (decide (start % 2 = 1)) != bottom
  let prev := if start = 0 then 2*k-1 else if start = 2*k then 11 else start-1
  ⟨x.natAbs,sign,[(.con (if back then prev else start),back)]⟩

def witness (k : Nat) (b : Bool) : State :=
  let w := sample k b
  ⟨[1,2,3,4,5,6].map (cell w k false),w.row.map (cell w k true)⟩

private def check (k : Nat) (b : Bool) : Prop :=
  let w := sample k b
  let s := witness k b
  let F := frame k
  let m := place k b
  Valid s ∧
  names s.1 = 1 :: (names s.1).tail ∧ names s.2 = 6 :: (names s.2).tail ∧
  ((names s.1).all fun i => decide (U s i ≤ U s (Y s) ∧ V s i ≤ V s (X s))) = true ∧
  ¬ Neg s (X s) ∧ ¬ Neg s (Y s) ∧ Both s w.i ∧ Both s w.j ∧
  Neg s w.i ∧ Neg s w.j ∧ U s w.i < U s w.j ∧ V s w.i < V s w.j ∧
  initial m F.root s.1 = initial m F.root s.2 ∧
  (gaps m F.root s.1).Perm F.top ∧ (gaps m F.root s.2).Perm F.bottom ∧
  Unique slotTag slotTag s ∧ I slotTag slotTag s = b.toNat ∧
  (tags slotTag s.1).Perm [0,2,4,6,8,10] ∧ (tags slotTag s.2).Perm [1,3,5,7,9,11]

set_option maxHeartbeats 3000000 in
private theorem checked (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 6) (b : Bool) :
    check k b := by
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp only [check,Valid,Select.Neg,Both,Other,Mem,Left,Right,Unique] <;>
    repeat' first | apply And.intro | decide +kernel

theorem regular (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 6) : Regular (frame k) := by
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel

private theorem slots (w : Record) (k : Nat) (bottom : Bool) (l : Local.Row) :
    Slots (l.map (cell w k bottom)) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,_,rfl⟩

structure Verified (k : Nat) (b : Bool) : Prop where
  proper : Proper (witness k b)
  clear : Clear (witness k b)
  base : Base (witness k b)
  length : (witness k b).1.length = 6
  display : Displays (frame k) (place k b) (witness k b)
  unique : Parity.Unique slotTag slotTag (witness k b)
  parity : I slotTag slotTag (witness k b) = b.toNat
  slots : Slots (witness k b).1 ∧ Slots (witness k b).2
  top : (tags slotTag (witness k b).1).Perm [0,2,4,6,8,10]
  bottom : (tags slotTag (witness k b).2).Perm [1,3,5,7,9,11]

theorem verified (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 6) (b : Bool) : Verified k b := by
  obtain ⟨v,u,w,last,x,y,i,j,a,c,up,dn,meet,t,g,nd,eq,p,q⟩ := checked k lower upper b
  let s := witness k b
  have ds : Distinct s := ⟨1,6,_,_,u,w,by decide⟩
  have clear : Clear s := by
    have both (z : Nat) (m : Mem s z) : U s z ≤ U s (Y s) ∧ V s z ≤ V s (X s) :=
      of_decide_eq_true (List.all_eq_true.mp last z m)
    exact ⟨fun z m => (both z m).1,fun z m => (both z m).2⟩
  have shape : Shape s (sample k b).i (sample k b).j := ⟨x,y,i,j,a,c,up,dn⟩
  exact ⟨⟨v,ds,clear_irred v ds clear⟩,clear,⟨_,_,shape⟩,rfl,⟨meet,t,g⟩,
    nd,eq,⟨slots (sample k b) k false [1,2,3,4,5,6],
      slots (sample k b) k true (sample k b).row⟩,p,q⟩

/-- The two displays share a fixed numbering, every slot occurs once
on its designated side, and the inversion invariant differs. -/
theorem opposite (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 6) :
    let s := witness k false
    let t := witness k true
    Seven.PairOn slotTag slotTag s t ∧ Clear s ∧ Base s ∧ Clear t ∧ Base t ∧
      Parity.Transport slotTag slotTag s t ∧ I slotTag slotTag s ≠ I slotTag slotTag t := by
  have a := verified k lower upper false
  have b := verified k lower upper true
  exact ⟨⟨a.proper,b.proper,Seven.slot_stable,Seven.slot_stable,a.unique,b.unique,
      ⟨_,_,_,regular k lower upper,a.display,b.display⟩⟩,
    a.clear,a.base,b.clear,b.base,⟨a.top.trans b.top.symm,a.bottom.trans b.bottom.symm⟩,
    by rw [a.parity,b.parity]; decide⟩

theorem points (k : Nat) : (frame k).points = (List.range 12).map point := by
  simp [Frame.points,frame,edge,both,next,show 1 ≠ 2*k by omega,show 3 ≠ 2*k by omega,
    show 5 ≠ 2*k by omega,show 7 ≠ 2*k by omega,show 9 ≠ 2*k by omega,show 11 ≠ 2*k by omega]
  rfl

/-- Each even point leads along T, each odd point along B. The only
wraps are 2k−1 to 0 and (when k < 6) 11 to 2k. -/
theorem numbered (k i : Nat) (small : i < 12) :
    (point i,point (next k i),[(.con i,false)]) ∈ (frame k).row (decide (i % 2 = 1)) := by
  have mem : i ∈ (if decide (i % 2 = 1) then [1,3,5,7,9,11] else [0,2,4,6,8,10]) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have row : (frame k).row (decide (i % 2 = 1)) =
      (if decide (i % 2 = 1) then [1,3,5,7,9,11] else [0,2,4,6,8,10]).flatMap (edge k) := by
    cases h : decide (i % 2 = 1) <;> rfl
  rw [row]
  exact List.mem_flatMap.mpr ⟨i,mem,List.mem_cons_self⟩

theorem successor (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 6) (i : Nat) (small : i < 12) :
    let E := (frame k).row (decide (i % 2 = 1))
    partner (endpoints E) (point i) = point (next k i) ∧
      partner (endpoints E) (point (next k i)) = point i ∧
      Diagram.label E (point i) = [(.con i,false)] ∧ Diagram.label E (point (next k i)) = [(.con i,true)] := by
  have reg := regular k lower upper
  have d := (verified k lower upper false).display
  have perfect := d.gap_perfect reg (decide (i % 2 = 1))
  have first := numbered k i small
  have back := d.reverse first
  have arc := List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) first
  exact ⟨perfect.get arc,perfect.get (perfect.paired arc).2,
    get_label (reg.row_nodup _) first,get_label (reg.row_nodup _) back⟩

end Qwe.Rauzy.SixDisplays
