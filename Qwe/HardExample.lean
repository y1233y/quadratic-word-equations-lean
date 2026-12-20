import Qwe.HardResult

/-! # Positive, negative and malformed examples -/
namespace Qwe.Hard.Example
open Bit

def a : Triple := ⟨0,1,2,by decide,by decide,by decide⟩
def b : Triple := ⟨0,3,4,by decide,by decide,by decide⟩
def c : Triple := ⟨3,4,5,by decide,by decide,by decide⟩
def d : Triple := ⟨1,4,5,by decide,by decide,by decide⟩

def yes := source 6 [a,b,c]
def no := source 6 [a,b,d]

theorem yes_bounded : Bounded 6 [a,b,c] := by simp [Bounded,a,b,c]
theorem no_bounded : Bounded 6 [a,b,d] := by simp [Bounded,a,b,d]

/-- Select triples 0 and 2. -/
theorem cover : ExactCover 6 [a,b,c] := by
  refine ⟨fun i => i != 1,?_⟩
  have all : ∀ x : Fin 6, degree (fun i => i != 1) x.val 0 [a,b,c] = 1 := by decide +kernel
  exact fun x h => all ⟨x,h⟩

/-- Vertices 2 and 3 force triples 0 and 1 respectively. Both contain 0. -/
theorem no_cover : ¬ ExactCover 6 [a,b,d] := by
  rintro ⟨f,h⟩
  have x := h 0 (by decide)
  have y := h 2 (by decide)
  have z := h 3 (by decide)
  cases e : f 0 <;> cases g : f 1 <;>
    simp [degree,covers,a,b,d,e,g] at x y z

theorem yes_accepted : Language (reduce yes) :=
  (correctness _).mp ⟨6,_,rfl,yes_bounded,cover⟩

theorem no_rejected : ¬ Language (reduce no) := by
  have d := (decode_iff no 6 [a,b,Example.d]).mpr ⟨rfl,no_bounded⟩
  rw [reduce_on d,←reduction_iff no_bounded]
  exact no_cover

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sizes :
    yes.length = 58 ∧ size (equation 6 [a,b,c]) = 171 ∧
    (reduce yes).length = 752 ∧ (transduce yes).2 = 1311 := by
  decide +kernel

theorem sample_accepts :
    (input 3 sample).length = 42 ∧ (certificate samplePath).length = 21 ∧
    machine (input 3 sample) (certificate samplePath) = (true,336) := by
  decide +kernel

/-- Unary alphabet, bad constant, excessive occurrences, reserved
command, inapplicable command, empty input. -/
theorem rejects :
    machine (input 1 ([],[])) [] = (false,18) ∧
    machine (input 2 ([.con 2],[.con 2])) (certificate [.cancel]) = (false,50) ∧
    machine (input 2 ([.var 0,.var 0,.var 0],[])) (certificate [.eraseL]) = (false,75) ∧
    machine (input 2 ([],[])) [true,true,true] = (false,17) ∧
    machine (input 2 ([],[])) (certificate [.eraseL]) = (false,23) ∧
    machine [] [] = (false,5) := by
  decide +kernel

end Qwe.Hard.Example
