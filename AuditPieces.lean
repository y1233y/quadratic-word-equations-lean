import Qwe.PaperPieces
import Qwe.Semantics

/-! Regression checks for the two rules of §5. A system with one constant
row per equation cannot contain an internal winner. Each extension or
cancellation consumes one letter of total solution length. Each erasure
consumes a piece without reducing that length. -/
namespace PieceTest
open Qwe.Signed
def ground (w : Row) := ∀ i, Free i w
def thin (s : Sys) := ∀ e ∈ s, ground e.1 ∨ ground e.2
def closed (s : Sys) := ∀ e ∈ s, ground e.1 ∧ ground e.2
def bound (s : Sys) (k : Nat) := thin s →
  ∃ h, Solves h s ∧ H h s + s.length ≤ k ∧ (H h s + s.length = k → closed s)
variable {s t : Sys} {u v w : Row} {k : Nat} {σ : Substitution} {x : Nat} {b : Bool}

@[simp] theorem thin_cons : thin ((u,v)::s) ↔ (ground u ∨ ground v) ∧ thin s := by
  simp [thin]
@[simp] theorem closed_cons : closed ((u,v)::s) ↔ (ground u ∧ ground v) ∧ closed s := by
  simp [closed]
@[simp] theorem var : ¬ground ((.var x,b)::w) :=
  fun h => h x _ List.mem_cons_self rfl
@[simp] theorem con {a : Nat} : ground ((.con a,b)::w) ↔ ground w := by
  simp [ground,Free]
theorem stable (pureRow : ground w) (σ : Substitution) : replaceRow σ w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨_ | _,c⟩
    · exact False.elim (var pureRow)
    rw [replace_cons,ih (con.mp pureRow)]
    rfl
theorem keep (sl : thin s) (σ : Substitution) : thin (replaceSys σ s) := by
  intro e m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  change ground (replaceRow σ a.1) ∨ ground (replaceRow σ a.2)
  rcases sl a h with l|r
  · exact .inl ((stable l σ).symm ▸ l)
  · exact .inr ((stable r σ).symm ▸ r)
theorem reflect (ok : IsRenaming σ) (cl : ground (replaceRow σ w)) : ground w := by
  obtain ⟨f,d,_,_,r⟩ := ok
  induction w with
  | nil => simp [ground,Free]
  | cons a w ih =>
    rcases a with ⟨_ | _,c⟩
    · cases c <;> simp [replaceToken,r,bar] at cl
    rw [con]
    apply ih
    exact con.mp cl

theorem swap (h : bound ((u,v)::s) k) : bound ((v,u)::s) k := by
  intro z
  obtain ⟨g,sol,le,eq⟩ := h (by simpa only [thin_cons,or_comm] using z)
  obtain ⟨e,t⟩ := solves_cons.mp sol
  have len : H g ((v,u)::s) = H g ((u,v)::s) := by rw [H_cons,H_cons,e]
  refine ⟨g,solves_cons.mpr ⟨e.symm,t⟩,by rw [len]; exact le,fun same => ?_⟩
  rw [len] at same
  obtain ⟨⟨a,b⟩,rest⟩ := closed_cons.mp (eq same)
  exact closed_cons.mpr ⟨⟨b,a⟩,rest⟩

theorem unwind (p : Piece s t) (h : bound t k) : bound s (k+1) := by
  induction p with
  | flip _ _ ih => exact swap (ih (swap h))
  | erase x b u v s =>
    intro z
    obtain ⟨g,sol,le,_⟩ := h (keep z _)
    refine ⟨back (remove x) g,?_,?_⟩
    · intro e m
      rw [expand_back,expand_back]
      exact sol _ (List.mem_map_of_mem m)
    · simp only [H,replaceSys,List.map_map,Function.comp_def,expand_back,List.length_map] at le ⊢
      exact ⟨Nat.le_succ_of_le le,by intro e; omega⟩
  | drop s =>
    intro z
    obtain ⟨g,sol,le,eq⟩ := h (thin_cons.mp z).2
    refine ⟨g,solves_cons.mpr ⟨rfl,sol⟩,?_,?_⟩
    · simpa [Nat.add_assoc] using Nat.succ_le_succ le
    · simp only [H_cons,expand_nil,List.length_cons,List.length_nil,Nat.zero_add]
      intro e
      exact closed_cons.mpr ⟨by simp [ground,Free],eq (by omega)⟩
  | cancel a b u v s =>
    intro z
    obtain ⟨g,sol,le,eq⟩ := h (by simpa using z)
    obtain ⟨e,r⟩ := solves_cons.mp sol
    have one : (read g (.con a,b)).length = 1 := by cases b <;> rfl
    refine ⟨g,solves_cons.mpr ⟨by rw [expand_cons,expand_cons,e],r⟩,?_⟩
    simp only [H_cons,expand_cons,List.length_append,List.length_cons,one] at le eq ⊢
    exact ⟨by omega,fun hit => by simpa using eq (by omega)⟩
  | @block x b d u v s rule free copy =>
    intro z
    simp only [thin_cons,var,false_or] at z
    have gp : ground d := fun i a m => z.1 i a (List.mem_append_left _ m)
    have gv : ground v := fun i a m => z.1 i a (List.mem_append_right _ m)
    have len : d.length = 1 := by
      rcases rule.2 with l|⟨c,m⟩
      · exact l
      · exact False.elim (gv x _ m rfl)
    let σ := prepend x b d
    obtain ⟨g,sol,le,eq⟩ := h (thin_cons.mpr ⟨.inr (by rw [stable gv]; exact gv),keep z.2 _⟩)
    have strict := Nat.lt_of_le_of_ne le (fun e => by
      have q := (closed_cons.mp (eq e)).1.1
      exact var q)
    have one : (expand g d).length = 1 := by
      obtain ⟨⟨_ | _,c⟩,rfl⟩ := List.length_eq_one_iff.mp len
      · exact False.elim (var gp)
      · cases c <;> rfl
    obtain ⟨e,r⟩ := solves_cons.mp sol
    have eqs : Solves (back σ g) s := by
      intro a m
      rw [expand_back,expand_back]
      exact r _ (List.mem_map_of_mem m)
    have lhs : expand (back σ g) ((.var x,b)::u) =
        expand g d ++ expand g ((.var x,b)::replaceRow σ u) := by
      rw [expand_back,replace_cons,replace_winner,List.append_assoc,List.singleton_append,expand_append]
    have tail : H (back σ g) s = H g (replaceSys σ s) := by
      simp [H,replaceSys,List.map_map,Function.comp_def,expand_back]
    refine ⟨back σ g,solves_cons.mpr ⟨?_,eqs⟩,?_⟩
    · rw [lhs,expand_back,replace_append,stable gp,expand_append,e]
    · rw [H_cons,lhs,List.length_append,one,tail,List.length_cons]
      rw [H_cons,List.length_cons,replaceSys_length] at strict
      unfold σ
      exact ⟨by omega,by intro bad; omega⟩

theorem lower (p : Pieces s k) : bound s k := by
  induction p with
  | done => exact fun _ => ⟨fun _ => [],by simp [Solves],by simp [H],by simp [closed]⟩
  | step a _ ih => exact unwind a ih
  | perm a _ ih =>
    intro sl
    obtain ⟨g,sol,le,eq⟩ := ih (fun e m => sl e (a.mem_iff.mpr m))
    have len := (a.map (fun e => (expand g e.1).length)).sum_nat
    refine ⟨g,sol.perm a.symm,?_,?_⟩
    · rw [H,len,a.length_eq]; exact le
    · rw [H,len,a.length_eq]
      exact fun hit e m => eq hit _ (a.mem_iff.mp m)
  | rename σ ok _ ih =>
    intro sl
    obtain ⟨g,sol,le,eq⟩ := ih (keep sl _)
    obtain ⟨sol',len⟩ := ok.undo sol
    refine ⟨_,sol',?_,?_⟩ <;> rw [len] <;> rw [replaceSys_length] at le eq
    · exact le
    · intro e p m
      have q := eq e _ (List.mem_map_of_mem m)
      exact ⟨reflect ok q.1,reflect ok q.2⟩

def a : Token := (.con 0,false)
def b' : Token := (.con 1,false)
def x' : Token := (.var 0,false)
def start : Sys := [([x'],[a,b']),([a,b'],[x'])]

theorem minimum (p : Pieces start k) : 7 ≤ k := by
  obtain ⟨g,sol,le,eq⟩ := lower p (by simp [start,x',a,b',ground,Free,thin])
  have v := (solves_cons.mp sol).1
  have h : H g start = 4 := by
    unfold start
    rw [H_cons,H_cons,v]
    rfl
  rw [h,show start.length = 2 from rfl] at le eq
  have bad : ¬ closed start := by simp [start,x',a,b',ground,Free]
  have ne := mt eq bad
  omega

theorem seven : Pieces start 7 := by
  have first : Piece start [([x'],[b']),([a,b'],[a,x'])] :=
    Piece.single (x := 0) (b := false) (y := a) (u := []) (v := [b'])
      (s := [([a,b'],[x'])]) (by decide) (.constant _ _)
  have next : Piece [([x'],[b']),([a,b'],[a,x'])] [([x'],[]),([a,b'],[a,b',x'])] :=
    Piece.single (x := 0) (b := false) (y := b') (u := []) (v := [])
      (s := [([a,b'],[a,x'])]) (by decide) (.constant _ _)
  have erase : Piece [([x'],[]),([a,b'],[a,b',x'])] [([],[]),([a,b'],[a,b'])] :=
    Piece.erase 0 false [] [] [([a,b'],[a,b',x'])]
  exact .step first (.step next (.step erase (.step (.drop _) (.step (.cancel 0 false _ _ _)
      (.step (.cancel 1 false _ _ _) (.step (.drop _) .done))))))

theorem no_six : ¬ Pieces start 6 := fun p => (by decide : ¬ 7 ≤ 6) (minimum p)
theorem start_balanced : Balanced start := by
  apply balanced_of_bounds
  intro i
  simp [start,x',a,b',bit,L,R]
  split <;> omega

theorem paper_minimum : PaperPieces start 7 ∧ ∀ j, PaperPieces start j → 7 ≤ j :=
  ⟨seven.toPaper start_balanced, fun _ p => minimum (p.certify start_balanced)⟩

#print axioms paper_minimum

theorem leading_only (p : Piece s t) (startEq : s = [([a,x'],[a,x'])]) :
    t = [([x'],[x'])] := by
  induction p with
  | erase | block | drop => cases startEq
  | cancel => cases startEq; rfl
  | flip _ _ ih =>
    cases startEq
    have e := ih rfl
    cases e
    rfl

theorem no_hidden : ¬ Piece [([a,x'],[a,x'])] [([a],[a])] := by
  intro step
  cases leading_only step rfl

theorem drop_unchanged (e : Row × Row) (p : Piece [([],[]),e] t) : t = [e] := by
  cases p with
  | drop => rfl
  | flip h _ => exact False.elim (h rfl)

end PieceTest

#print axioms PieceTest.drop_unchanged

#print axioms PieceTest.no_hidden

#print axioms PieceTest.seven
#print axioms PieceTest.no_six


namespace FollowWitness
open Qwe

def h : Val := fun _ => [0]
def xy : Eqn := ([.var 0],[.var 1])
def middle : Eqn := ([],[.var 1])

-- The former example may erase X as a Nielsen move, but not while
-- following the nonempty valuation. The intermediate equation fails, too.
theorem no_bad_erasure : Solves h xy ∧ Step xy middle ∧
    ¬ Good h xy h middle ∧ ¬ FollowPath h middle ∧ FollowPath h xy := by
  refine ⟨rfl,Step.eraseL (x := 0) (u := []) (v := [.var 1]),?_,?_,follow_solution rfl⟩
  · intro bad
    have changed : ∀ {g f}, Good h ([.var 0],[.var 1]) g f → g ≠ h := by
      intro g f st
      cases st with
      | eraseL empty | eraseR empty => cases empty
      | extendL _ _ eq =>
        intro same
        have e := congrFun same 0
        simp [put,h,image] at eq e
        simp [eq] at e
      | extendR _ _ eq =>
        intro same
        have e := congrFun same 1
        simp [put,h,image] at eq e
        simp [eq] at e
    exact changed bad rfl
  · intro tr
    have bad : ([] : List Nat) = [0] := tr.solves
    cases bad

-- After a tie the winner changes from a nonempty image to the empty word.
-- The ordinary constructor cannot accept this valuation update.
theorem tie_must_erase {v : Val} {x : Nat} (nonempty : v x ≠ []) :
    ¬ (∀ i, v i ≠ [] → put v x [] i ≠ []) := by
  intro keeps
  exact keeps x nonempty (by simp [put])

#print axioms no_bad_erasure
#print axioms tie_must_erase
#print axioms Qwe.follow_solution
end FollowWitness
