import Qwe.PaperPotential
import Qwe.Rauzy

/-! §5.2. A boundary between positions k and k+1 cuts off an initial
union of components if it splits no connected component. The two
contiguity and order properties identify these unions in either row.
The proof of connectedness also covers the one-name pair. -/
namespace Qwe.Signed.Blocks
variable {u v : List Nat} {k : Nat}

def InitialBlocks (u v : List Nat) (k : Nat) : Prop :=
  ∀ {x y}, Joined u v x y → u.idxOf x < k → u.idxOf y < k

def Connected (u v : List Nat) : Prop := ∀ x ∈ u, ∀ y ∈ u, Joined u v x y

theorem common_iff_initial (nd : u.Nodup) (p : u.Perm v) (pos : 0 < k) (le : k ≤ u.length) :
    Common u v k ↔ InitialBlocks u v k := by
  constructor
  · intro h x y e l; exact closed nd p h e l
  · intro good
    have lt : k-1 < u.length := by omega
    have m := List.getElem_mem lt
    have e : u.idxOf u[k-1] + 1 = k := by rw [nd.idxOf_getElem]; omega
    have last : Last u v u[k-1] := by
      intro y path
      have h := good path (by omega)
      omega
    rw [←e]
    exact (last_iff nd p m).mp last

theorem connected_iff (nd : u.Nodup) (p : u.Perm v) (ne : u ≠ []) :
    Connected u v ↔ ∀ k, 0 < k → k < u.length → ¬Common u v k := by
  have pos : 0 < u.length := List.length_pos_iff.mpr ne
  have first : u[0] ∈ u := List.getElem_mem pos
  have i0 : u.idxOf u[0] = 0 := nd.idxOf_getElem 0 pos
  constructor
  · intro con k h l c
    have last := List.getElem_mem l
    have lt := closed nd p c (con _ first _ last) (by omega)
    rw [nd.idxOf_getElem] at lt
    omega
  · intro ir
    obtain ⟨z,path,last,_⟩ := representative (v := v) first
    have bound := List.idxOf_lt_length_of_mem path.ends.2
    have eq : u.idxOf z + 1 = u.length := by
      apply Classical.byContradiction
      intro bad
      exact ir _ (Nat.succ_pos _) (by omega) ((last_iff nd p path.ends.2).mp last)
    have all (i : Nat) (hi : i ∈ u) : Joined u v u[0] i := by
      have lt := List.idxOf_lt_length_of_mem hi
      exact contiguous path hi (by omega) (by omega)
    intro x hx y hy
    exact (all x hx).symm.trans (all y hy)

structure InversionGraph (u v : List Nat) : Prop where
  intervals : ∀ {x y z}, Joined u v x y → z ∈ u →
    ((u.idxOf x ≤ u.idxOf z ∧ u.idxOf z ≤ u.idxOf y) ∨
      (v.idxOf x ≤ v.idxOf z ∧ v.idxOf z ≤ v.idxOf y)) → Joined u v x z
  order : ∀ {x y}, x ∈ u → y ∈ u → ¬Joined u v x y →
    (u.idxOf x < u.idxOf y ↔ v.idxOf x < v.idxOf y)
  prefixes : ∀ k, 0 < k → k ≤ u.length → (Common u v k ↔ InitialBlocks u v k)
  reversed : ∀ k, 0 < k → k ≤ v.length → (Common u v k ↔ InitialBlocks v u k)
  irreducible : u ≠ [] → ((∀ k, 0 < k → k < u.length → ¬Common u v k) ↔ Connected u v)

theorem inversion_graph (nd : u.Nodup) (p : u.Perm v) : InversionGraph u v where
  intervals := contiguous_both p
  order := same_order p
  prefixes := fun _ pos le => common_iff_initial nd p pos le
  reversed := fun _ pos le => Iff.trans ⟨Common.symm, Common.symm⟩
    (common_iff_initial (p.nodup nd) p.symm pos le)
  irreducible := fun ne => (connected_iff nd p ne).symm

end Qwe.Signed.Blocks

namespace Qwe.Rauzy
open Signed.Blocks

theorem irred_iff_connected {s : State} (v : Valid s) (ne : s.1 ≠ []) :
    Irred s ↔ Connected (names s.1) (names s.2) := by
  have pos : names s.1 ≠ [] := by simpa [names] using ne
  have iff := (inversion_graph v.1 v.2).irreducible pos
  simpa only [Irred,Signed.Common,names,List.length_map] using iff

end Qwe.Rauzy
