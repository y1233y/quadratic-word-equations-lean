import Qwe.FiveSixMatrix

/-! Forward certificates. The winning rows specify ordinary moves in
the normalized checker. No path in the reverse direction is assumed. -/
namespace Qwe.Rauzy.Promote.Check
open Select Inversion Finite

inductive Certificate where
  | blocked (support : List Nat)
  | go (wins : List Bool) (i j e : Nat)

def limit (six : Bool) := if six then 13 else 10

def verify (six : Bool) (p : Local.Row) : Certificate → Bool
  | .blocked support =>
    six && nonzeroKernel (mat (state p)) (names (state p).1) support.contains
  | .go wins i j e =>
    match Local.replay p wins with
    | none => false
    | some q =>
      let s := state q
      decide (wins.length ≤ limit six) && clear s && shape s i j &&
        (if six then extra s i j e && nonsingular (mat s) [X s,Y s,i,j,e] else true)

def verifyAll (six : Bool) : List Local.Row → List Certificate → Bool
  | [],[] => true
  | p::ps,c::cs => verify six p c && verifyAll six ps cs
  | _,_ => false

def Reaches (six : Bool) (p : Local.Row) : Prop :=
  (six = true → Full (mat (state p)) (names (state p).1)) →
    ∃ d q, Local.Path p d q ∧ d ≤ limit six ∧ Clear (state q) ∧
      (if six then Five (state q) else Base (state q))

variable {six : Bool} {p : Local.Row}

theorem verify_sound {c : Certificate} (h : verify six p c = true) : Reaches six p := by
  intro full
  cases c with
  | blocked support =>
    obtain ⟨e,k⟩ := Bool.and_eq_true _ _ |>.mp h
    exact False.elim (singular k (full e))
  | go wins i j e =>
    cases eq : Local.replay p wins with
    | none => simp [verify,eq] at h
    | some q =>
      simp only [verify,eq,Bool.and_eq_true] at h
      obtain ⟨⟨⟨le,cl⟩,sh⟩,rest⟩ := h
      refine ⟨_,_,Local.replay_path eq,of_decide_eq_true le,clear_ok cl,?_⟩
      cases six
      · exact ⟨_,_,shape_ok sh⟩
      · obtain ⟨ext,det⟩ := (Bool.and_eq_true _ _).mp rest
        obtain ⟨other,ni,nj⟩ := extra_ok ext
        exact ⟨i,j,e,shape_ok sh,other,ni,nj,nonsingular_ok det⟩

theorem all_sound {ps : List Local.Row} {cs : List Certificate}
    (h : verifyAll six ps cs = true) : ∀ p ∈ ps, Reaches six p := by
  induction ps generalizing cs with
  | nil => simp
  | cons a ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hm
      · exact verify_sound head
      · exact ih tail _ hm

end Qwe.Rauzy.Promote.Check
