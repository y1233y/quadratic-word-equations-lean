import Qwe.SelectDefs
import Qwe.PaperInversionGraph

/-! §5.2 gives a path of inversions from the top head to every name.
Here we pass that path to the edge-closure formulation used in §§10–13. -/
namespace Qwe.Rauzy.Select

variable {s : State} {i j : Nat}

def Connected (s : State) : Prop :=
  ∀ P : Nat → Prop, P (X s) →
    (∀ {i j : Nat}, Mem s i → Mem s j → Edge s i j → P i → P j) →
    ∀ i, Mem s i → P i

private theorem at_front (l : List Nat) : l.idxOf (l.headD 0) = 0 := by
  cases l <;> simp

private theorem initial_set {l : List Nat} {k : Nat} (nd : l.Nodup) (m : i ∈ l) :
    i ∈ l.take k ↔ l.idxOf i < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro p
    have lt := List.idxOf_lt_length_of_mem m
    exact ⟨_,by omega,List.getElem_idxOf lt⟩

theorem connected (v : Proper s) : Connected s := by
  intro P start closed z mz
  have first := x_mem v
  have ne : s.1 ≠ [] := by
    intro empty
    simp [Mem, names, empty] at first
  have joined := (irred_iff_connected v.1 ne).mp v.2.2 _ first z mz
  suffices follow : ∀ {i j}, Signed.Blocks.Joined (names s.1) (names s.2) i j →
      P i → P j from follow joined start
  intro i j path
  induction path with
  | refl => exact id
  | step path edge mem ih =>
    intro hi
    refine closed path.ends.2 mem ?_ (ih hi)
    unfold Edge U V
    unfold Signed.Blocks.Edge at edge
    omega

theorem Connected.irred (conn : Connected s) (v : Valid s) : Irred s := by
  intro k pos lt common
  let P := fun i => U s i < k
  have nd := v.1
  have nd' := v.2.nodup nd
  have both (i : Nat) (hit : Mem s i) : P i ↔ V s i < k :=
    (initial_set nd hit).symm.trans
      (common.mem_iff.trans (initial_set nd' (v.2.mem_iff.mp hit)))
  have all : ∀ i, Mem s i → P i := by
    apply conn
    · change (names s.1).idxOf ((names s.1).headD 0) < k
      rwa [at_front]
    · intro a b ma mb edge ha
      apply Classical.byContradiction
      intro hb
      have va := (both a ma).mp ha
      have vb := mt (both b mb).mpr hb
      unfold P at ha hb
      exact edge (by omega)
  have le : k < (names s.1).length := by simpa [names] using lt
  have e := all _ (List.getElem_mem le)
  unfold P U at e
  rw [nd.idxOf_getElem] at e
  omega

end Qwe.Rauzy.Select
