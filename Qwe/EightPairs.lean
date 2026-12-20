import Std

/-! Numbered eight-name diagrams. Points 0,...,2k−1 form the root
cycle and the remaining points, if any, form the other one. We check
only the combinatorial choice of exchanges here. No path of moves on
a displayed state is assumed, constructed or counted in this file. -/
namespace Qwe.Rauzy.EightPairs

abbrev Pair := Nat × Nat

def T (i : Nat) := if i % 2 = 0 then i+1 else i-1

def B (k i : Nat) :=
  if i % 2 = 0 then
    if i = 0 then 2*k-1 else if i = 2*k then 15 else i-1
  else
    if i+1 = 2*k then 0 else if i = 15 then 2*k else i+1

/-- Partner at a retained point after bypassing the deleted pair. -/
def bypass (M : Nat → Nat) (e : Pair) (i : Nat) :=
  if M i = e.1 then M e.2 else if M i = e.2 then M e.1 else M i

def Admissible (k : Nat) (e : Pair) : Prop :=
  0 < e.1 ∧ e.1 < e.2 ∧ e.2 < 16 ∧ e ≠ (1, 2*k-1) ∧
    (if k = 8 then e.1 % 2 = e.2 % 2 else e.1 < 2*k ∧ 2*k ≤ e.2)

def Avoid (e : Pair) (i : Nat) : Prop := e.1 ≠ i ∧ e.2 ≠ i

def Candidate (k : Nat) (e : Pair) : Prop :=
  Admissible k e ∧ Avoid e 1 ∧ Avoid e (2*k-1)

/-- In either deletion order the other pair must not become an edge.
One root neighbor survives, and both new neighbors of 0 are distinct. -/
def Compatible (k : Nat) (e f : Pair) : Prop :=
  Avoid e f.1 ∧ Avoid e f.2 ∧
  bypass T e f.1 ≠ f.2 ∧ bypass (B k) e f.1 ≠ f.2 ∧
  ((Avoid e 1 ∧ Avoid f 1) ∨ (Avoid e (2*k-1) ∧ Avoid f (2*k-1))) ∧
  bypass (bypass T e) f 0 ≠ bypass (bypass (B k) e) f 0

def Step (k : Nat) (e f : Pair) : Prop := Compatible k e f ∧ Compatible k f e

instance (k : Nat) (e : Pair) : Decidable (Admissible k e) := by
  unfold Admissible
  infer_instance

instance (e : Pair) (i : Nat) : Decidable (Avoid e i) := by unfold Avoid; infer_instance

instance (k : Nat) (e : Pair) : Decidable (Candidate k e) := by unfold Candidate; infer_instance

instance (k : Nat) (e f : Pair) : Decidable (Compatible k e f) := by
  unfold Compatible
  infer_instance

instance (k : Nat) (e f : Pair) : Decidable (Step k e f) := by unfold Step; infer_instance

inductive Chain (k : Nat) (allow : Pair → Prop) : Pair → Pair → Nat → Prop where
  | nil {e} : allow e → Chain k allow e e 0
  | cons {e f g n} : allow e → Step k e f → Chain k allow f g n → Chain k allow e g (n+1)

variable {k m n : Nat} {e f g : Pair} {allow : Pair → Prop}

theorem Step.symm (h : Step k e f) : Step k f e := ⟨h.2,h.1⟩

theorem Chain.start (a : Chain k allow e f n) : allow e := by
  cases a <;> assumption

theorem Chain.append (a : Chain k allow e f m) (b : Chain k allow f g n) :
    Chain k allow e g (m+n) := by
  induction a with
  | nil => simpa using b
  | cons first step _ ih =>
    rw [Nat.succ_add]
    exact .cons first step (ih b)

theorem Chain.reverse (a : Chain k allow e f n) : Chain k allow f e n := by
  induction a with
  | nil h => exact .nil h
  | cons first step rest ih =>
    exact ih.append (.cons rest.start step.symm (.nil first))

def hub (k : Nat) : Pair := (2, if k = 8 then 4 else 2*k)

/-- The two entries specify the intermediate vertices on a route to
the hub. A repeated vertex contributes no edge. -/
private def routes (k : Nat) : List (Pair × Pair) :=
  let h := hub k
  let short := fun e => (e,h)
  (h,h) :: (match k with
    | 2 => [short (1,6), short (1,7), short (1,8), short (1,9), ((2,8),(1,6))]
    | 3 => [short (3,8), short (3,10), short (4,7), short (4,9)]
    | 4 => [short (3,10), short (3,12), short (4,9), short (4,11)]
    | 5 => [short (3,12), short (3,14), short (4,11), short (4,13)]
    | 6 => [short (3,14), short (4,13), short (4,15)]
    | 7 => [short (4,15), short (5,15), short (6,15), short (7,15), ((6,14),(4,15))]
    | 8 => [short (3,7), short (3,9), short (5,7), short (6,8)]
    | _ => [])

private def stay (k : Nat) (e : Pair) := Admissible k e ∧ (k = 2 ∨ Candidate k e)

private instance (k : Nat) (e : Pair) : Decidable (stay k e) := by unfold stay; infer_instance

private def link (k : Nat) (e f : Pair) := decide (e = f ∨ Step k e f)

private def pairs (k : Nat) : List Pair :=
  ((List.range 16).flatMap fun x => (List.range 16).map (fun y => (x,y))).filter
    (fun p => decide (Admissible k p))

private def test (k : Nat) :=
  decide (stay k (hub k)) &&
  ((routes k).all fun (u,v) => decide (stay k u ∧ stay k v) && link k u v && link k v (hub k)) &&
  ((pairs k).all fun p => (routes k).any fun r => link k p r.1)

private theorem check_2 : test 2 = true := by decide +kernel
private theorem check_3 : test 3 = true := by decide +kernel
private theorem check_4 : test 4 = true := by decide +kernel
private theorem check_5 : test 5 = true := by decide +kernel
private theorem check_6 : test 6 = true := by decide +kernel
private theorem check_7 : test 7 = true := by decide +kernel
private theorem check_8 : test 8 = true := by decide +kernel

private theorem checked (lo : 2 ≤ k) (hi : k ≤ 8) : test k = true := by
  have inRange : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases inRange with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8

private theorem covered (a : Admissible k e) : e ∈ pairs k := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨e.1,List.mem_range.mpr (Nat.lt_trans a.2.1 a.2.2.1),?_⟩,
    decide_eq_true a⟩
  exact List.mem_map.mpr ⟨e.2,List.mem_range.mpr a.2.2.1,rfl⟩

private theorem prepend (h : allow e) (l : link k e f = true) (p : Chain k allow f g n) :
    ∃ m, m ≤ n+1 ∧ Chain k allow e g m := by
  rcases of_decide_eq_true l with rfl|s
  · exact ⟨_,Nat.le_succ _,p⟩
  · exact ⟨_,Nat.le_refl _,.cons h s p⟩

private theorem to_hub (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (x : allow e)
    (accept : ∀ p, stay k p → allow p) :
    ∃ n, n ≤ 3 ∧ Chain k allow e (hub k) n := by
  have pass := checked lo hi
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨good,all⟩,any⟩ := pass
  obtain ⟨⟨u,v⟩,m,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp any e (covered a))
  have path := List.all_eq_true.mp all (u,v) m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at path
  obtain ⟨⟨⟨a,b⟩,uv⟩,last⟩ := path
  obtain ⟨i,li,p⟩ := prepend (accept v b) last (.nil (accept _ good))
  obtain ⟨j,lj,q⟩ := prepend (accept u a) uv p
  obtain ⟨n,ln,r⟩ := prepend x h q
  exact ⟨n,by omega,r⟩

private theorem through_hub (lo : 2 ≤ k) (hi : k ≤ 8)
    (a : Admissible k e) (b : Admissible k f) (x : allow e) (y : allow f)
    (accept : ∀ p, stay k p → allow p) : ∃ n, n ≤ 6 ∧ Chain k allow e f n := by
  obtain ⟨i,li,p⟩ := to_hub lo hi a x accept
  obtain ⟨j,lj,q⟩ := to_hub lo hi b y accept
  exact ⟨i+j,by omega,p.append q.reverse⟩

/-- With at least six points on the root cycle, all intermediate pairs
can be taken away from both neighbors of the root. -/
theorem connected (lo : 3 ≤ k) (hi : k ≤ 8) (a : Candidate k e) (b : Candidate k f) :
    ∃ n, n ≤ 6 ∧ Chain k (Candidate k) e f n :=
  through_hub (by omega) hi a.1 b.1 a b
    (fun _ h => h.2.resolve_left (by omega))

/-- With just four root points every candidate avoiding both neighbors
uses point 2. Temporarily allow one neighbor in the exchange. -/
theorem connected_all (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (b : Admissible k f) :
    ∃ n, n ≤ 6 ∧ Chain k (Admissible k) e f n :=
  through_hub lo hi a b a b (fun _ h => h.1)

theorem four_forces_two (a : Candidate 2 e) : e.1 = 2 := by
  simp only [Candidate,Admissible,Avoid,show (2 : Nat) ≠ 8 by decide,ite_false] at a
  omega

theorem four_no_step (a : Candidate 2 e) (b : Candidate 2 f) : ¬Step 2 e f :=
  fun h => h.1.1.1 ((four_forces_two a).trans (four_forces_two b).symm)

/-- A four-point root cycle permits the sharper two-exchange route.
Each choice reaches at least two of the same three intermediate pairs. -/
private theorem four_choices (h : Candidate 2 e) :
    (Step 2 e (1,4) ∧ Step 2 e (1,7)) ∨
    (Step 2 e (1,7) ∧ Step 2 e (1,10)) ∨
    (Step 2 e (1,10) ∧ Step 2 e (1,4)) := by
  have all : ((pairs 2).filter fun p => decide (Candidate 2 p)).all
      (fun p => decide ((Step 2 p (1,4) ∧ Step 2 p (1,7)) ∨
        (Step 2 p (1,7) ∧ Step 2 p (1,10)) ∨
        (Step 2 p (1,10) ∧ Step 2 p (1,4)))) = true := by decide +kernel
  exact of_decide_eq_true
    (List.all_eq_true.mp all e (List.mem_filter.mpr ⟨covered h.1,decide_eq_true h⟩))

theorem four_exchange (a : Candidate 2 e) (b : Candidate 2 f) :
    ∃ g, Admissible 2 g ∧ g.1 = 1 ∧ Avoid g 3 ∧ Step 2 e g ∧ Step 2 g f := by
  rcases four_choices a with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
    rcases four_choices b with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    first
    | exact ⟨_,by decide,rfl,by decide,p,u.symm⟩
    | exact ⟨_,by decide,rfl,by decide,p,v.symm⟩
    | exact ⟨_,by decide,rfl,by decide,q,u.symm⟩
    | exact ⟨_,by decide,rfl,by decide,q,v.symm⟩

/-- For every type, the neighbor 2k−1 always remains available. -/
theorem connected_keep_last (lo : 2 ≤ k) (hi : k ≤ 8) (a : Candidate k e) (b : Candidate k f) :
    ∃ n, n ≤ 6 ∧ Chain k (fun p => Admissible k p ∧ Avoid p (2*k-1)) e f n := by
  by_cases eq : k = 2
  · subst k
    obtain ⟨g,h,_,last,u,v⟩ := four_exchange a b
    exact ⟨2,by decide,.cons ⟨a.1,a.2.2⟩ u (.cons ⟨h,last⟩ v (.nil ⟨b.1,b.2.2⟩))⟩
  exact through_hub lo hi a.1 b.1 ⟨a.1,a.2.2⟩ ⟨b.1,b.2.2⟩
    (fun _ h => ⟨h.1,(h.2.resolve_left eq).2.2⟩)

end Qwe.Rauzy.EightPairs
