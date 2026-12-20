import Qwe.PaperGroupOrder

/-! Each extra name in a nonempty cell contributes a separate parallel
cycle. After these contractions there is a bijection of signed orders
with the template from which the empty cells were deleted. -/
namespace Qwe.Rauzy.Return.Paper
open Select Marked
variable {s t : State} {f : Nat → Nat} {d : Bool} {i j : Nat}

namespace Groups
variable (h : Groups s t d f)
include h

/-- Counting the extra parallel edges in all nonempty groups at once. -/
theorem parallel_count (p : Pinned s f) (v : Proper s) (w : Proper t) :
    cycles s + (restricted s t f).1.length = cycles (restricted s t f) + s.1.length := by
  induction n : s.1.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases inj : Injective s f
    · obtain ⟨same,len⟩ := h.single_cycles inj v w
      rw [same,←n,len]
    obtain ⟨u,vu,gr,pin,same,len,added⟩ := h.contract_one p v inj
    have next := ih u.1.length (by omega) gr pin vu rfl
    rw [same,added]
    omega

end Groups
end Qwe.Rauzy.Return.Paper
