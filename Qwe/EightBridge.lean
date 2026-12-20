import Qwe.EightBuild

/-! §9.2. Each compatible transition in the finite graph has two
actual intermediate displays. Their parities are opposite. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Select Seven Seven.Fuse Promote Parity
variable {F G H : Frame} {m n : Place} {s t : State} {e f : Pair}
  {k : Nat} {p : Nat → Point} {D E : Expansion} {l r : Tag}

def Has (F : Frame) (p : Nat → Point) (e : Pair) (s : State) :=
  Port F (p e.1) (p e.2) s

structure Witness (F G H : Frame) (p : Nat → Point) (e f : Pair) (l r : Tag)
    (D E : Expansion) (t : State) : Prop where
  six : Proper t
  sixNames : names t.1 = [1,2,3,4,5,6]
  sixIndex : Parity.Unique (tag (tag l)) (tag (tag r)) t
  seven : Proper (expandState E t)
  sevenNames : (names (expandState E t).1).Perm (7 :: names t.1)
  sevenIndex : Parity.Unique (tag l) (tag r) (expandState E t)
  eight : Proper (expandState D (expandState E t))
  eightIndex : Parity.Unique l r (expandState D (expandState E t))
  display : ∃ m, Displays H m t ∧ Displays G m (expandState E t) ∧
    Displays F m (expandState D (expandState E t))
  left : Has F p e (expandState D (expandState E t))
  right : Has F p f (expandState D (expandState E t))

private theorem assemble (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (b : Admissible k f)
    (step : Step k e f) (x : Cut F (p e.1) (p e.2) 8 G D)
    (y : Cut G (p f.1) (p f.2) 7 H E)
    (ds : Displays F n s) (sl : Parity.Stable l) (sr : Parity.Stable r)
    (u : Parity.Unique l r s)
    (d : Displays H m t) (v : Proper t) (clear : Clear t) (base : Base t)
    (ns : names t.1 = [1,2,3,4,5,6]) :
    Witness F G H p e f l r D E t := by
  obtain ⟨o,d₆,x₀,x₁,y₀,y₁⟩ := pin_both d v.1 ns p e f
  have d₇ := y.expand_display d₆ y₀ y₁
  have d₈ := x.expand_display d₇ x₀ x₁
  obtain ⟨v₇,v₈,tail⟩ := preserve_tail c reg ds.reversible lo hi a b step x y d₆ v clear ns d₇
  have fresh : 7 ∉ names t.1 := by rw [ns]; decide
  have fresh' : 8 ∉ names t.1 := by rw [ns]; decide
  have free : 8 ∉ names (expandState E t).1 := by rw [(y.occurrences d₆).1.mem_iff,ns]; decide
  have pair : Shared s (expandState D (expandState E t)) := ⟨_,_,_,reg,ds,d₈⟩
  have u₈ := pair.unique sl sr u
  have u₇ := x.unique_small reg d₇ v₇ free x₀ x₁ v₈ sl sr u₈
  have u₆ := y.unique_small (x.regular reg) d₆ v fresh y₀ y₁ v₇
    (Fuse.stable sl) (Fuse.stable sr) u₇
  have emb := Emb.expand v₇ v₈.1
  have small : Emb t (expandState D (expandState E t)) id :=
    (Emb.expand v v₇.1).trans emb
  exact ⟨v,ns,u₆,v₇,(y.occurrences d₆).1,u₇,v₈,u₈,⟨_,d₆,d₇,d₈⟩,
    c.port reg lo hi a d₈ v₈ tail u₈ (x.other d₇ v₇ free) x₀ x₁ v base small fresh',
    c.port reg lo hi b d₈ v₈ tail u₈ (emb.other (y.other d₆ v fresh)) y₀ y₁ v base small fresh⟩

private theorem descend (reg : Regular F) (rg : Regular G) (rh : Regular H)
    (sl : Parity.Stable l) (sr : Parity.Stable r)
    (a : Witness F G H p e f l r D E s) (b : Witness F G H p e f l r D E t)
    (eq : I l r (expandState D (expandState E s)) = I l r (expandState D (expandState E t))) :
    I (tag (tag l)) (tag (tag r)) s = I (tag (tag l)) (tag (tag r)) t := by
  obtain ⟨_,a₆,a₇,a₈⟩ := a.display
  obtain ⟨_,b₆,b₇,b₈⟩ := b.display
  have six : PairOn (tag (tag l)) (tag (tag r)) s t :=
    ⟨a.six,b.six,Fuse.stable (Fuse.stable sl),Fuse.stable (Fuse.stable sr),
      a.sixIndex,b.sixIndex,⟨_,_,_,rh,a₆,b₆⟩⟩
  have seven : PairOn (tag l) (tag r) (expandState E s) (expandState E t) :=
    ⟨a.seven,b.seven,Fuse.stable sl,Fuse.stable sr,a.sevenIndex,b.sevenIndex,⟨_,_,_,rg,a₇,b₇⟩⟩
  have ns : (names s.1).Perm (names t.1) := by rw [a.sixNames,b.sixNames]
  have nt := a.sevenNames.trans ((List.Perm.cons 7 ns).trans b.sevenNames.symm)
  exact (six.reduction_any E ns).parity seven ((seven.reduction_any D nt).parity
    ⟨a.eight,b.eight,sl,sr,a.eightIndex,b.eightIndex,⟨_,_,_,reg,a₈,b₈⟩⟩ eq)

/-- The input state only supplies labels and a parity. The intermediate
state works for both pairs and has exactly that parity. -/
theorem Coordinates.bridge (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (b : Admissible k f)
    (step : Step k e f) (ds : Displays F n s) (sl : Parity.Stable l) (sr : Parity.Stable r)
    (u : Parity.Unique l r s) :
    ∃ t, Proper t ∧ Has F p e t ∧ Has F p f t ∧ I l r s = I l r t := by
  have rev := ds.reversible
  obtain ⟨G,D,x⟩ := c.first_cut reg rev lo hi a 8
  obtain ⟨H,E,y⟩ := c.second_cut reg rev lo hi a b step x 7
  obtain ⟨j,z,jl,jh,coord⟩ := c.six reg rev lo hi a b step x y
  have rg := x.regular reg
  have rh := y.regular rg
  obtain ⟨A,states⟩ := SixDisplays.shape jl jh rh (y.reversible rg (x.reversible reg rev)) coord
  let t := SixDisplays.restored A j
  have both (i : Bool) : Witness F G H p e f l r D E (t i) := by
    obtain ⟨m,d,blanked,ns⟩ := states i
    have w := SixDisplays.verified j jl jh i
    have h := Bare.of_blank blanked.symm
    obtain ⟨_,num⟩ := Numbering.of_bare w.proper.1 h
    exact assemble c reg lo hi a b step x y ds sl sr u d (h.proper w.proper)
      (NumberedClear w.proper num w.clear) ((Emb.numbered num w.proper).base w.proper w.base) ns
  let full := fun i => expandState D (expandState E (t i))
  have ne : I l r (full false) ≠ I l r (full true) := by
    apply fun h => SixDisplays.restored_opposite (d := A) (l := tag (tag l)) (r := tag (tag r))
      (s := t false) jl jh ?_ (descend reg rg rh sl sr (both false) (both true) h)
    intro i
    obtain ⟨_,a₆,_⟩ := (both false).display
    obtain ⟨_,b₆,_⟩ := (both i).display
    exact ⟨(both false).six,(both i).six,Fuse.stable (Fuse.stable sl),Fuse.stable (Fuse.stable sr),
      (both false).sixIndex,(both i).sixIndex,⟨_,_,_,rh,a₆,b₆⟩⟩
  have hit : ∃ i, I l r s = I l r (full i) := by
    by_cases h : I l r s = I l r (full false)
    · exact ⟨_,h⟩
    · refine ⟨true,?_⟩
      unfold I at h ne ⊢
      omega
  obtain ⟨i,eq⟩ := hit
  exact ⟨full i,(both i).eight,(both i).left,(both i).right,eq⟩

end Qwe.Rauzy.EightPairs
