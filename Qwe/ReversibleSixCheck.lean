import Qwe.ReversibleSixRows

/-! A certificate specifies a directed path in each direction and the
three non-head names of a full five-name restriction at the turning point. -/
namespace Qwe.Rauzy.Promote.Check
open Select Inversion Finite

def testSix (p : Local.Row) (out back : List Bool) (i j e : Nat) : Bool :=
  match Local.replay p out with
  | none => false
  | some q =>
    let s := state q
    decide (out.length ≤ 14) && decide (back.length ≤ 14) &&
      clear s && shape s i j && extra s i j e &&
      nonsingular (mat s) [X s,Y s,i,j,e] && Local.replay q back == some p

def testSixAll : List Local.Row → List (List Bool × List Bool × Nat × Nat × Nat) → Bool
  | [],[] => true
  | p::ps,(out,back,i,j,e)::cs => testSix p out back i j e && testSixAll ps cs
  | _,_ => false

def SixLoop (p : Local.Row) : Prop :=
  ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧ Clear (state q) ∧ Five (state q) ∧
    k ≤ 14 ∧ d ≤ 14

theorem verify_six_rounds {ps cs} (ok : testSixAll ps cs = true) :
    ∀ p ∈ ps, SixLoop p := by
  induction ps generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨out,back,i,j,e⟩ := c
      obtain ⟨first,tail⟩ := (Bool.and_eq_true _ _).mp ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · cases eq : Local.replay r out with
        | none => simp [testSix,eq] at first
        | some q =>
          simp only [testSix,eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at first
          obtain ⟨⟨⟨⟨⟨⟨lo,lb⟩,cl⟩,sh⟩,ext⟩,det⟩,ret⟩ := first
          obtain ⟨o,ni,nj⟩ := extra_ok ext
          exact ⟨_,_,_,Local.replay_path eq,Local.replay_path ret,clear_ok cl,
            ⟨i,j,e,shape_ok sh,o,ni,nj,nonsingular_ok det⟩,lo,lb⟩
      · exact ih tail _ mem

end Qwe.Rauzy.Promote.Check
