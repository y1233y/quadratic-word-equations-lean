import Qwe.SevenRelease
import Qwe.SevenConflict

/-! §9.2, Endpoint lemma. Count replacements of deleted pairs, separately
from the number of ordinary moves or runs implementing each replacement. -/
namespace Qwe.Rauzy.Seven.Endpoint
open Diagram Inversion Marked Promote

/-- The ambient diagram remains fixed. The state, its placement and
its chosen projection are allowed to change together. -/
structure Config (F : Frame) where
  s : State
  m : Place
  t : State
  regular : Regular F
  proper : Proper s
  display : Displays F m s
  clear : Clear s
  pr : Projects s t
  base : Q t

variable {F G : Frame} {A D E : Config F} {i j k n : Nat} {x y : Point}
  {b : Bool} {u : State} {p : Nat → Point}

def Config.keeps (A : Config F) := Retains A.s A.t A.m
def Config.deleted (A : Config F) := Hides A.s A.t A.m

/-- One exchange opens i on the eight-name projection, then chooses
a new admissible pair avoiding the root and its two neighbors.
The pointwise formula says exactly which pairs remain deleted.
The two paths witness reversibility on the original diagram. -/
def Exchange (A D : Config F) : Prop :=
  ∃ i u G k p f,
    Hidden A.s A.t i ∧ Opening F A.s A.t A.m i u G k p ∧
    EightPairs.Candidate k f ∧ ¬ A.deleted (p f.1) (p f.2) ∧
    (∀ x y, D.deleted x y ↔ EitherOrder x y (p f.1) (p f.2) ∨
      (A.deleted x y ∧ ¬ EitherOrder x y (A.m i false) (A.m i true))) ∧
    LiftBound swapCost A.s D.s ∧ LiftBound swapCost D.s A.s

/-- The index counts actual exchanges. In particular, keeping the
same configuration takes zero exchanges. -/
inductive Walk {F : Frame} : Config F → Nat → Config F → Prop where
  | nil (A : Config F) : Walk A 0 A
  | snoc {A D E : Config F} {n : Nat} : Walk A n D → Exchange D E → Walk A (n+1) E

def Can (A : Config F) (bound : Nat) (goal : Config F → Prop) :=
  ∃ n D, n ≤ bound ∧ Walk A n D ∧ goal D

theorem Walk.trans (first : Walk A n D) (second : Walk D k E) : Walk A (n+k) E := by
  induction second with
  | nil => exact first
  | snoc _ step ih => exact .snoc ih step

theorem Walk.cost (path : Walk A n D) :
    LiftBound (n * swapCost) A.s D.s ∧ LiftBound (n * swapCost) D.s A.s := by
  induction path with
  | nil => simp only [Nat.zero_mul]; exact ⟨LiftBound.zero (Equivalent.refl _),LiftBound.zero (Equivalent.refl _)⟩
  | @snoc D E n path step ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,out,back⟩ := step
    rw [Nat.succ_mul]
    refine ⟨ih.1.trans out,?_⟩
    rw [Nat.add_comm]
    exact back.trans ih.2

private theorem remains (a : Opening F A.s A.t A.m i u G k p) :
    Hidden A.s u j ↔ Hidden A.s A.t j ∧ j ≠ i := by
  simp only [Hidden,a.perm.mem_iff,List.mem_cons]
  exact ⟨fun h => ⟨⟨h.1,fun m => h.2 (.inr m)⟩,fun e => h.2 (.inl e)⟩,
    fun h => ⟨h.1.1,fun m => Or.elim m h.2 h.1.2⟩⟩

private theorem removal (a : Opening F A.s A.t A.m i u G k p)
    (hi : Hidden A.s A.t i) (x y : Point) :
    Hides A.s u A.m x y ↔ A.deleted x y ∧ ¬ EitherOrder x y (A.m i false) (A.m i true) := by
  constructor
  · rintro ⟨j,c,h,rfl,rfl⟩
    obtain ⟨hj,diff⟩ := (remains a).mp h
    refine ⟨⟨j,c,hj,rfl,rfl⟩,?_⟩
    have ne := hj.disjoint A.proper A.pr A.base.1 A.display A.regular hi diff c
    exact fun h => Or.elim h (fun eq => ne false eq.1) (fun eq => ne true eq.1)
  · rintro ⟨⟨j,c,hj,rfl,rfl⟩,notPair⟩
    refine ⟨j,c,(remains a).mpr ⟨hj,?_⟩,rfl,rfl⟩
    intro same
    subst j
    cases c
    · exact notPair (.inl ⟨rfl,rfl⟩)
    · exact notPair (.inr ⟨rfl,rfl⟩)

private theorem fresh (a : Opening F A.s A.t A.m i u G k p)
    {f : EightPairs.Pair} (candidate : EightPairs.Candidate k f)
    (left : p f.1 ≠ A.m i b) (right : p f.2 ≠ A.m i b) :
    ¬ A.deleted (p f.1) (p f.2) := by
  rintro ⟨j,c,hj,e,g⟩
  by_cases eq : j = i
  · subst j
    by_cases same : c = b
    · exact left (same ▸ e.symm)
    have diff : (!c) = b := by cases c <;> cases b <;> simp_all
    exact right (diff ▸ g.symm)
  have hidden := (remains a).mpr ⟨hj,eq⟩
  have mem := a.coord.mem (Nat.lt_trans candidate.1.2.1 candidate.1.2.2.1)
  rcases point_cases a.display mem with root|⟨r,hr,z,hz⟩
  · exact Nat.ne_of_lt candidate.1.1 ((a.coord.inj a.reg (by decide : 0 < 2*8)
      (Nat.lt_trans candidate.1.2.1 candidate.1.2.2.1)).mp (a.coord.root.trans root.symm))
  exact hidden.retained A.proper a.pr a.ok A.display A.regular hr c z (e.trans hz)

/-- The obstruction can occur only if the projected top edge
at the required point ends at the bottom neighbor of the root. -/
private theorem release (a : Opening F A.s A.t A.m i u G k p)
    (hi : Hidden A.s A.t i) (ok : T G (A.m i b) ≠ B F F.root) :
    ∃ D, Exchange A D ∧ D.keeps (A.m i b) := by
  have avoid (small : k = 2) (eq : A.m i b = p 2) : False :=
    ok (eq.symm ▸ a.next A.proper A.display A.regular A.clear small)
  obtain ⟨f,hf,left,right⟩ := a.coord.spare a.reg a.lo a.hi (A.m i b) avoid
  obtain ⟨w,o,z,vw,cw,dw,pw,qw,all,out,back⟩ :=
    swap_projected A.proper A.clear A.display a.pr a.ok a.base a.reg a.display
      a.root.symm a.lo a.hi a.coord hf
  let D : Config F := ⟨w,o,z,A.regular,vw,dw,cw,pw,qw⟩
  refine ⟨D,⟨i,u,G,k,p,f,hi,a,hf,fresh a hf left right,?_,out,back⟩,?_⟩
  · exact fun x y => (all x y).trans (or_congr_right (removal a hi x y))
  · have r := a.keeps A.proper A.display A.regular A.pr A.base hi b
    intro j hj c eq
    rcases (all (A.m i b) (o j (!c))).mp ⟨j,c,hj,eq,rfl⟩ with
      (⟨e,_⟩|⟨e,_⟩)|⟨l,d,h,e,_⟩
    · exact left e.symm
    · exact right e.symm
    · exact r l h d e

/-- Try the two openings independently, both from A. The two
obstructions would traverse the same original top edge in opposite
directions along the path from the bottom neighbor of the root. -/
theorem either_one (A : Config F) (edge : T F x = y) :
    Can A 1 (fun D => D.keeps x ∨ D.keeps y) := by
  by_cases hit : A.keeps x ∨ A.keeps y
  · exact ⟨0,A,by decide,.nil A,hit⟩
  obtain ⟨i,b,hi,rfl⟩ := lost (x := x) (fun h => hit (.inl h))
  obtain ⟨j,c,hj,rfl⟩ := lost (x := y) (fun h => hit (.inr h))
  obtain ⟨u,G,k,p,a⟩ := opening hi A.proper A.display A.regular A.clear A.pr A.base
  obtain ⟨w,H,l,r,d⟩ := opening hj A.proper A.display A.regular A.clear A.pr A.base
  by_cases first : T G (A.m i b) = B F F.root
  · have ok : T H (A.m j c) ≠ B F F.root := no_double A.proper A.display A.regular
      A.pr A.base hi hj a.pr a.ok a.perm a.display a.reg a.root
      d.pr d.ok d.perm d.display d.reg d.root edge first
    obtain ⟨D,step,keep⟩ := release (A := A) d hj ok
    exact ⟨1,D,by decide,.snoc (.nil A) step,.inr keep⟩
  obtain ⟨D,step,keep⟩ := release (A := A) a hi first
  exact ⟨1,D,by decide,.snoc (.nil A) step,.inl keep⟩

/-- If the first exchange retained only the other endpoint y, the
next opening restores the top edge from x to y. This rules out the
only obstruction, and the second exchange retains x. -/
theorem free_one (D : Config F) (edge : T F x = y)
    (hy : y ∈ F.points) (ny : y ≠ F.root) (ay : y ≠ B F F.root)
    (one : D.keeps x ∨ D.keeps y) :
    Can D 1 (fun E => E.keeps x) := by
  by_cases hit : D.keeps x
  · exact ⟨0,D,by decide,.nil D,hit⟩
  obtain ⟨i,b,hi,rfl⟩ := lost hit
  obtain ⟨u,G,k,p,a⟩ := opening hi D.proper D.display D.regular D.clear D.pr D.base
  have keep : Retains D.s D.t D.m y := one.resolve_left hit
  have my := (keep.mono a.sub).mem D.display a.display a.reg a.ok hy ny
  have mx := pin_points a.display a.reg a.ok i (a.perm.mem_iff.mpr List.mem_cons_self) b
  have top := (a.survive D.display D.regular mx my).1 edge
  obtain ⟨E,step,last⟩ := release (A := D) a hi (b := b) (fun e => ay (top.symm.trans e))
  exact ⟨1,E,by decide,.snoc (.nil D) step,last⟩

theorem prescribed_two (A : Config F) (edge : T F x = y)
    (hy : y ∈ F.points) (ay : Interior F y) :
    Can A 2 (fun D => D.keeps x) := by
  obtain ⟨n,D,le,path,one⟩ := either_one A edge
  obtain ⟨j,E,le',path',last⟩ := free_one D edge hy ay.1 ay.2.2 one
  exact ⟨n+j,E,Nat.add_le_add le le',path.trans path',last⟩

/-- Endpoint lemma of §9.2. Each exchange replaces a single member
of J, with a path in each direction. Either endpoint can be prescribed. -/
theorem endpoint_lemma (A : Config F) (hx : x ∈ F.points) (edge : T F x = y)
    (ax : Interior F x) (ay : Interior F y) :
    Can A 1 (fun D => D.keeps x ∨ D.keeps y) ∧
    Can A 2 (fun D => D.keeps x) ∧ Can A 2 (fun D => D.keeps y) := by
  obtain ⟨hy,_,rev⟩ := (A.display.gap_perfect A.regular false).closed hx
  subst y
  exact ⟨either_one A rfl,prescribed_two A rfl hy ay,prescribed_two A rev hx ax⟩

end Qwe.Rauzy.Seven.Endpoint
