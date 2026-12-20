import Qwe.SevenLong

/-! A four-point root cycle. In a projection to seven names the
point opposite the root cannot have survived. Opening its pair
restores that cycle. Any retained outside point can be prescribed. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {k : Nat}
    {y : Point} {p : Nat → Point}

def ShortRoot (F : Frame) := T F (second F) = B F F.root

private theorem position (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (short : ShortRoot F) (pu : Projects s u) (vu : Proper u)
    (e : Displays G m u) (rg : Regular G) (root : G.root = F.root)
    {j : Nat} (c : EightPairs.Coordinates G j k p) (lo : 2 ≤ k) (hi : k ≤ j)
    (hx : second F ∈ G.points) : p 2 = second F ∧ k = 2 := by
  obtain ⟨up,dn⟩ := retained_neighbors v d reg cl pu vu e rg root c (by omega)
  have top : p 1 = T F F.root := by rw [←up,←c.root,c.top _ (by omega)]; rfl
  have last : p (2*k-1) = B F F.root := by rw [←dn,←c.root,c.bottom _ (by omega)]; rfl
  have at1 : p 1 ∈ G.points := c.mem (by omega)
  have atq : p (2*k-1) ∈ G.points := c.mem (by omega)
  obtain ⟨_,_,_,_,model⟩ := pu
  have two := (model.survive d reg e rg root at1 hx).2
    (show B F (p 1) = second F by rw [top];rfl)
  rw [c.bottom _ (by omega),EightPairs.lower,ite_eq_right (by decide),ite_eq_right (by omega),
    ite_eq_right (by omega)] at two
  have eq := (model.survive d reg e rg root hx atq).1 (last.symm ▸ short)
  rw [←two,c.top _ (by omega)] at eq
  have num := (c.inj rg (show EightPairs.T 2 < 2*j by change 3 < _; omega) (by omega)).mp eq
  change 3 = 2*k-1 at num
  exact ⟨two,by omega⟩

theorem opposite_hidden (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (short : ShortRoot F) (pr : Projects s t) (q : Q t) :
    ∃ i b, Hidden s t i ∧ m i b = second F := by
  have pu := pr
  obtain ⟨_,_,_,_,model⟩ := pu
  obtain ⟨G,rg,e,root,sub⟩ := model.display d reg
  obtain ⟨p,c⟩ := EightPairs.enumerate_seven rg e q
  have orig : F.root ∈ F.points := sub (root ▸ show G.root ∈ G.points from
    c.root ▸ c.mem (by decide : 0 < 2*7))
  have x : second F ∈ F.points :=
    ((d.gap_perfect reg true).closed ((d.gap_perfect reg false).closed orig).1).1
  have miss : second F ∉ G.points := fun h =>
    absurd (position v d reg cl short pr q.1 e rg root c (by decide) (by decide) h).2 (by decide)
  have ne : second F ≠ F.root := fun h => miss (by rw [h,←root,←c.root]; exact c.mem (by decide))
  obtain ⟨i,hi,b,h⟩ := (point_cases d x).resolve_left ne
  exact ⟨i,b,⟨hi,fun ht => miss (h.symm ▸ pin_points e rg q.1 i ht b)⟩,h.symm⟩

theorem short_available (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (short : ShortRoot F) (pr : Projects s t) (q : Q t)
    (outside : ¬ Connected F F.root y) (hy : y ∈ F.points) (ret : Retains s t m y) :
    Exposed F (second F) y s := by
  obtain ⟨i,b,h,hit⟩ := opposite_hidden v d reg cl short pr q
  obtain ⟨u,G,k,p,pu,vu,_,ns,rg,e,root,_,lo,hi,c,_,offer⟩ := h.open_pair v cl pr q reg d
  have mx : second F ∈ G.points := hit ▸ pin_points e rg vu i (ns.mem_iff.mpr List.mem_cons_self) b
  obtain ⟨two,rfl⟩ := position v d reg cl short pu vu e rg root c lo hi mx
  have ay := away v d reg outside
  have sub : names t.1 ⊆ names u.1 := fun _ a => ns.mem_iff.mpr (List.mem_cons_of_mem _ a)
  obtain ⟨j,hj,rfl⟩ := c.preimage ((ret.mono sub).mem d e rg vu hy ay.1)
  obtain ⟨up,dn⟩ := retained_neighbors v d reg cl pu vu e rg root c (by decide)
  have one : p 1 = T F F.root := by rw [←up,←c.root,c.top _ (by decide)]; rfl
  have three : p 3 = B F F.root := by rw [←dn,←c.root,c.bottom _ (by decide)]; rfl
  have ne : p j ≠ second F := fun h' => ret i h b (hit.trans h'.symm)
  have z : j ≠ 0 := by rintro rfl; exact ay.1 (c.root.trans root)
  have a : j ≠ 1 := by rintro rfl; exact ay.2.1 one
  have a' : j ≠ 2 := by rintro rfl; exact ne two
  have f : j ≠ 3 := by rintro rfl; exact ay.2.2 three
  have cand : EightPairs.Candidate 2 (2,j) := by
    simp [EightPairs.Candidate,EightPairs.Admissible,EightPairs.Avoid]; omega
  rw [←two]
  exact offer (2,j) cand

end Qwe.Rauzy.Seven
