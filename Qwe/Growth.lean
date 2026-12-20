import Qwe.Systems

/-!
# Reversing a derivation of a balanced system (§5.3–5.4)

A piece is recorded by its syntactic effect on a finite list of equations.
The prefix taken by a single winner may be a whole block, provided the
block or its involution occurs in a resulting row. A single constant is
also permitted. We prove the positive and negative block formulas and
derive the length bound from these witnesses.

The existence of a short decomposition for every satisfiable balanced
system is separate. The last section sums local piece counts when a
minimum-length equation is selected at each stage.
-/

namespace Qwe.Signed

@[simp] theorem expand_append (h : Assignment) (a b : Row) :
    expand h (a ++ b) = expand h a ++ expand h b := by
  simp [expand]

@[simp] theorem expand_cons (h : Assignment) (a : Token) (b : Row) :
    expand h (a :: b) = read h a ++ expand h b := by
  simp [expand]

@[simp] theorem expand_nil (h : Assignment) : expand h [] = [] := rfl

private theorem read_flip (h : Assignment) (a : Token) :
    read h (a.1, !a.2) = bar (read h a) := by
  rcases a with ⟨a, b⟩
  cases b <;> simp [read]

@[simp] theorem expand_bar (h : Assignment) (a : Row) :
    expand h (bar a) = bar (expand h a) := by
  induction a with
  | nil => rfl
  | cons t ts ih =>
    have hh : bar (t :: ts) = bar ts ++ [(t.1, !t.2)] := by simp [bar]
    rw [hh]
    rw [expand_append, ih, expand_cons, expand_cons, read_flip,
      expand_nil, List.append_nil, bar_append]

@[simp] theorem solves_cons {h : Assignment} {a b : Row} {s : Sys} :
    Solves h ((a,b)::s) ↔ expand h a = expand h b ∧ Solves h s := by
  simp [Solves]

@[simp] theorem H_cons (h : Assignment) (a b : Row) (s : Sys) :
    H h ((a,b)::s) = (expand h a).length + H h s := rfl

private theorem H_le {a b : Row} {h : Assignment} {s : Sys} (m : (a,b) ∈ s) :
    (expand h a).length ≤ H h s := by
  induction s with
  | nil => cases m
  | cons e t ih =>
    rcases e with ⟨u,v⟩
    rw [H_cons]
    rcases List.mem_cons.mp m with eq | mem
    · cases eq
      exact Nat.le_add_right ..
    · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)

/-- A syntactic witness that a prefix has a copy in the output.
A single constant needs no such copy. -/
inductive Visible (s : Sys) : Row → Prop where
  | empty : Visible s []
  | constant (a : Nat) (b : Bool) : Visible s [(.con a,b)]
  | left {d u v w : Row} (mem : ((u ++ d) ++ v, w) ∈ s) : Visible s d
  | right {d u v w : Row} (mem : (w, (u ++ d) ++ v) ∈ s) : Visible s d
  | flipped {d : Row} (other : Visible s (bar d)) : Visible s d

theorem Visible.bound {s : Sys} {d : Row} {h : Assignment}
    (vis : Visible s d) (sol : Solves h s) : (expand h d).length ≤ 1 + H h s := by
  induction vis with
  | empty => simp
  | constant a b => cases b <;> simp [read, bar]
  | left mem =>
    have l := H_le (h := h) mem
    simp only [expand_append, List.length_append] at l
    omega
  | right mem =>
    have l := H_le (h := h) mem
    have eq := sol _ mem
    simp only at eq
    rw [eq] at l
    simp only [expand_append, List.length_append] at l
    omega
  | flipped _ ih => simpa using ih

/-! ## Signed substitutions -/

abbrev Substitution := Nat → Row

def replaceToken (σ : Substitution) (a : Token) : Row :=
  match a.1 with
  | .con _ => [a]
  | .var i => if a.2 then bar (σ i) else σ i

def replaceRow (σ : Substitution) (u : Row) : Row := u.flatMap (replaceToken σ)

def replaceSys (σ : Substitution) (s : Sys) : Sys :=
  s.map fun e => (replaceRow σ e.1, replaceRow σ e.2)

def back (σ : Substitution) (h : Assignment) : Assignment :=
  fun i => expand h (σ i)

@[simp] theorem replace_cons (σ : Substitution) (t : Token) (u : Row) :
    replaceRow σ (t :: u) = replaceToken σ t ++ replaceRow σ u := rfl

@[simp] theorem replace_append (σ : Substitution) (u v : Row) :
    replaceRow σ (u ++ v) = replaceRow σ u ++ replaceRow σ v := by
  simp [replaceRow]

theorem expand_back (σ : Substitution) (h : Assignment) (u : Row) :
    expand (back σ h) u = expand h (replaceRow σ u) := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    rw [expand_cons, ih, replace_cons, expand_append]
    rcases t with ⟨_ | _, b⟩ <;> cases b <;> simp [replaceToken, read, back]

private theorem system_back {σ : Substitution} {s : Sys} {h : Assignment}
    (sol : Solves h (replaceSys σ s)) :
    Solves (back σ h) s ∧ H (back σ h) s = H h (replaceSys σ s) := by
  constructor
  · intro e mem
    rw [expand_back, expand_back]
    exact sol _ (List.mem_map_of_mem mem)
  · simp [H, replaceSys, List.map_map, Function.comp_def, expand_back]


def remove (x : Nat) : Substitution := fun j => if j = x then [] else [(.var j,false)]

/-- Give the signed winner the indicated prefix. This chooses the
corresponding substitution for its unbarred variable. -/
def prepend (x : Nat) (b : Bool) (d : Row) : Substitution :=
  fun j => if j = x then
      let w := d ++ [(.var x,b)]
      if b then bar w else w
    else [(.var j,false)]

@[simp] theorem replace_winner (x : Nat) (b : Bool) (d : Row) :
    replaceToken (prepend x b d) (.var x,b) = d ++ [(.var x,b)] := by
  cases b <;> simp [replaceToken, prepend]

@[simp] theorem replace_mate (x : Nat) (b : Bool) (d : Row) :
    replaceToken (prepend x b d) (.var x,!b) = (.var x,!b) :: bar d := by
  have aux : bar [((Sym.var x),b)] = [(Sym.var x,!b)] := rfl
  cases b <;> simp [replaceToken, prepend, bar_append, aux]

def Free (x : Nat) (w : Row) : Prop := ∀ t ∈ w, t.1 ≠ .var x

def FreeSys (x : Nat) (s : Sys) : Prop :=
  ∀ e ∈ s, Free x e.1 ∧ Free x e.2

theorem replace_free {x : Nat} {w : Row} (hw : Free x w) (b : Bool) (d : Row) :
    replaceRow (prepend x b d) w = w := by
  induction w with
  | nil => rfl
  | cons t u ih =>
    have ht := hw t (List.mem_cons_self ..)
    rw [replace_cons, ih (fun z h => hw z (List.mem_cons_of_mem t h))]
    rcases t with ⟨_ | _, r⟩
    · rename_i j
      have hne : j ≠ x := by intro eq; subst j; exact ht rfl
      cases r <;> simp [replaceToken, prepend, hne, bar]
    · rfl

theorem replace_free_sys {x : Nat} {s : Sys} (hs : FreeSys x s) (b : Bool) (d : Row) :
    replaceSys (prepend x b d) s = s := by
  induction s with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨u,v⟩
    obtain ⟨hu,hv⟩ := hs (u,v) (List.mem_cons_self ..)
    change (replaceRow (prepend x b d) u,replaceRow (prepend x b d) v) ::
      replaceSys (prepend x b d) t = _
    rw [replace_free hu, replace_free hv, ih (fun e h => hs e (List.mem_cons_of_mem _ h))]

/-- A prefix counted in one piece is nonempty. An extension by
more than one symbol requires the other occurrence of the winner
in the opposite row of this very equation (§5.3). -/
def AllowedPrefix (x : Nat) (d v : Row) : Prop :=
  d ≠ [] ∧ (d.length = 1 ∨ ∃ c : Bool, (.var x,c) ∈ v)

/-- One actual piece of Lemma 12. Select the first equation. The last
constructor permits the same operation from the opposite row. -/
inductive Piece : Sys → Sys → Prop where
  | erase (x : Nat) (b : Bool) (u v : Row) (s : Sys) :
      Piece (((.var x,b)::u,v)::s) (replaceSys (remove x) (((.var x,b)::u,v)::s))
  | cancel (a : Nat) (b : Bool) (u v : Row) (s : Sys) :
      Piece (((.con a,b) :: u, (.con a,b) :: v) :: s) ((u,v) :: s)
  | drop (s : Sys) : Piece (([],[]) :: s) s
  | block {x : Nat} {b : Bool} {d u v : Row} {s : Sys}
      (rule : AllowedPrefix x d v) (free : Free x d)
      (copy : Visible
        ((((.var x,b) :: replaceRow (prepend x b d) u), replaceRow (prepend x b d) v) ::
          replaceSys (prepend x b d) s) d) :
      Piece ((((.var x,b) :: u), d ++ v) :: s)
        ((((.var x,b) :: replaceRow (prepend x b d) u), replaceRow (prepend x b d) v) ::
          replaceSys (prepend x b d) s)
  | flip {u v a b : Row} {s t : Sys} (selected : (u,v) ≠ ([],[]))
      (p : Piece ((u,v) :: s) ((a,b) :: t)) :
      Piece ((v,u) :: s) ((b,a) :: t)


namespace Piece
variable {x : Nat} {b : Bool} {d u v w : Row} {s : Sys}

/-- A complete positive run after deleting whole rotations. The letters
in d are transferred to the end of the prefix preceding x. -/
theorem positive (ne : d ≠ []) (hd : Free x d) (hu : Free x u) (hv : Free x v) (hw : Free x w)
    (hs : FreeSys x s) :
    Piece ((((.var x,b) :: u), d ++ (v ++ ((.var x,b) :: w))) :: s)
      ((((.var x,b) :: u), v ++ d ++ ((.var x,b) :: w)) :: s) := by
  have rt : replaceRow (prepend x b d) (v ++ ((.var x,b) :: w)) =
      v ++ d ++ ((.var x,b) :: w) := by
    rw [replace_append, replace_free hv, replace_cons, replace_winner, replace_free hw]
    simp
  have cp : Visible
      ((((.var x,b) :: replaceRow (prepend x b d) u),
        replaceRow (prepend x b d) (v ++ ((.var x,b)::w))) :: replaceSys (prepend x b d) s) d := by
    rw [rt]
    exact .right (u := v) (v := (.var x,b)::w) (w := _) (List.mem_cons_self ..)
  have step := block ⟨ne,.inr ⟨b,List.mem_append_right _ List.mem_cons_self⟩⟩ hd cp
  rw [rt, replace_free hu, replace_free_sys hs] at step
  exact step

/-- For a negative winner the transferred block crosses the barred
occurrence, which reverses the order and flips all signs. -/
theorem negative (ne : d ≠ []) (hd : Free x d) (hu : Free x u) (hv : Free x v) (hw : Free x w)
    (hs : FreeSys x s) :
    Piece ((((.var x,b) :: u), d ++ (v ++ ((.var x,!b) :: w))) :: s)
      ((((.var x,b) :: u), v ++ ((.var x,!b) :: (bar d ++ w))) :: s) := by
  have rt : replaceRow (prepend x b d) (v ++ ((.var x,!b) :: w)) =
      (v ++ [(.var x,!b)]) ++ bar d ++ w := by
    rw [replace_append, replace_free hv, replace_cons, replace_mate, replace_free hw]
    simp
  have cp : Visible
      ((((.var x,b) :: replaceRow (prepend x b d) u),
        replaceRow (prepend x b d) (v ++ ((.var x,!b)::w))) :: replaceSys (prepend x b d) s) d := by
    rw [rt]
    exact .flipped (.right (u := v ++ [(.var x,!b)]) (v := w) (w := _) (List.mem_cons_self ..))
  have step := block ⟨ne,.inr ⟨!b,List.mem_append_right _ List.mem_cons_self⟩⟩ hd cp
  rw [rt, replace_free hu, replace_free_sys hs] at step
  simpa using step

/-- In a single extension the loser either is a constant or has a
surviving occurrence (possibly barred) in the reduced system. -/
theorem single {y : Token} (hy : y.1 ≠ .var x)
    (visible : Visible
        ((((.var x,b) :: replaceRow (prepend x b [y]) u), replaceRow (prepend x b [y]) v) ::
          replaceSys (prepend x b [y]) s) [y]) :
    Piece ((((.var x,b) :: u), y :: v) :: s)
        ((((.var x,b) :: replaceRow (prepend x b [y]) u), replaceRow (prepend x b [y]) v) ::
          replaceSys (prepend x b [y]) s) :=
  block ⟨by simp,.inl rfl⟩ (by simpa [Free] using hy) visible

end Piece


/-- An exact identity for undoing the prefix of a piece. -/
private theorem undo_prefix {h : Assignment} {σ : Substitution}
    {d u v a b : Row} {s : Sys}
    (hx : replaceRow σ u = d ++ a) (hy : replaceRow σ v = d ++ b)
    (sol : Solves h ((a,b) :: replaceSys σ s)) :
    Solves (back σ h) ((u,v) :: s) ∧
    H (back σ h) ((u,v) :: s) =
       (expand h d).length + H h ((a,b) :: replaceSys σ s) := by
  obtain ⟨eq,res⟩ := solves_cons.mp sol
  obtain ⟨st,ht⟩ := system_back res
  constructor
  · apply solves_cons.mpr
    exact ⟨by rw [expand_back, expand_back, hx, hy, expand_append, expand_append, eq], st⟩
  · rw [H_cons, H_cons, ht, expand_back, hx, expand_append, List.length_append, Nat.add_assoc]

private theorem swap_head {h : Assignment} {u v : Row} {s : Sys}
    (sol : Solves h ((u,v)::s)) :
    Solves h ((v,u)::s) ∧ H h ((v,u)::s) = H h ((u,v)::s) := by
  obtain ⟨eq,res⟩ := solves_cons.mp sol
  exact ⟨solves_cons.mpr ⟨eq.symm,res⟩, by rw [H_cons, H_cons, eq]⟩

/-- Each reverse piece at most doubles 1 + H. This follows from
the substitution identity and the position of the copied block. -/
theorem Piece.undo {s t : Sys} {h : Assignment} (p : Piece s t) (sol : Solves h t) :
    ∃ g, Solves g s ∧ 1 + H g s ≤ 2 * (1 + H h t) := by
  induction p with
  | erase x b u v s =>
    obtain ⟨grows,eq⟩ := system_back sol
    exact ⟨_,grows,by omega⟩
  | cancel c b u v s =>
    obtain ⟨eq,res⟩ := solves_cons.mp sol
    refine ⟨h, solves_cons.mpr ⟨?_,res⟩,?_⟩
    · rw [expand_cons, expand_cons, eq]
    · have hl : (read h (.con c,b)).length = 1 := by cases b <;> rfl
      rw [H_cons, H_cons, expand_cons, List.length_append, hl]
      omega
  | drop s =>
    exact ⟨h,solves_cons.mpr ⟨rfl,sol⟩, by rw [H_cons, expand_nil, List.length_nil]; omega⟩
  | @block x b d u v s _ free copy =>
    let σ := prepend x b d
    have left : replaceRow σ ((.var x,b) :: u) = d ++ ((.var x,b) :: replaceRow σ u) := by
      rw [replace_cons, replace_winner]
      simp
    have right : replaceRow σ (d ++ v) = d ++ replaceRow σ v := by
      rw [replace_append, replace_free free]
    obtain ⟨ss,eq⟩ := undo_prefix left right sol
    have cap := copy.bound sol
    exact ⟨_,ss,by rw [eq]; unfold σ; omega⟩
  | flip _ _ ih =>
    obtain ⟨flipped,eqout⟩ := swap_head sol
    obtain ⟨g,sg,hg⟩ := ih flipped
    obtain ⟨answer,eqin⟩ := swap_head sg
    exact ⟨g,answer,by omega⟩

/-- A signed renaming permutes names, independently deciding whether
to bar each variable. Both occurrences of a name use the same choice. -/
def IsRenaming (σ : Substitution) : Prop :=
  ∃ (f : Nat → Nat) (d : Nat → Bool),
    (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
    ∀ i, σ i = [(.var (f i),d i)]

theorem IsRenaming.undo {σ : Substitution} {h : Assignment} {s : Sys}
    (_ok : IsRenaming σ) (sol : Solves h (replaceSys σ s)) :
    Solves (back σ h) s ∧ H (back σ h) s = H h (replaceSys σ s) :=
  system_back sol

/-- Reordering equations and signed renaming carry no cost.
Removing a trivial empty equation is counted as one piece. -/
inductive Pieces : Sys → Nat → Prop where
  | done : Pieces [] 0
  | step {s t : Sys} {k : Nat} (part : Piece s t) (tail : Pieces t k) :
      Pieces s (k+1)
  | perm {s t : Sys} {k : Nat} (order : s.Perm t) (tail : Pieces t k) :
      Pieces s k
  | rename {s : Sys} {k : Nat} (σ : Substitution) (ok : IsRenaming σ)
      (tail : Pieces (replaceSys σ s) k) : Pieces s k

private theorem sum_perm {s t : List Nat} (order : s.Perm t) : s.sum = t.sum := by
  induction order with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- Reconstruct a solution from a derivation of k pieces. -/
theorem restore {s : Sys} {k : Nat} (r : Pieces s k) :
    ∃ h, Solves h s ∧ 1 + H h s ≤ 2 ^ k := by
  induction r with
  | done => exact ⟨fun _ => [], by simp [Solves], by simp [H]⟩
  | step part _ ih =>
    obtain ⟨h,sol,bound⟩ := ih
    obtain ⟨g,sg,hg⟩ := part.undo sol
    exact ⟨g,sg,by rw [Nat.pow_succ]; omega⟩
  | @perm s t k order _ ih =>
    obtain ⟨h,sol,bound⟩ := ih
    have heq : H h s = H h t := sum_perm (order.map (fun e => (expand h e.1).length))
    exact ⟨h,fun e mem => sol e (order.mem_iff.mp mem),by rw [heq]; exact bound⟩
  | rename σ ok _ ih =>
    obtain ⟨h,sol,cap⟩ := ih
    obtain ⟨valid,eq⟩ := ok.undo sol
    exact ⟨back σ h,valid,by rw [eq]; exact cap⟩


/-! ## Summing the costs of successive equations (§5.4) -/

/-- A schedule on q remaining equations charging n pieces. Each charge
is bounded by K times the p-th power of one plus the selected length.
The selected length is no larger than the average. -/
inductive Schedule (M K p : Nat) : Nat → Nat → Prop where
  | done : Schedule M K p 0 0
  | select {q n c t : Nat} (small : (t+1) * (q+1) ≤ M)
      (cost : c ≤ K * (t+1)^p) (rest : Schedule M K p q n) :
      Schedule M K p (q+1) (c+n)

namespace Schedule
variable {M K p q n : Nat}

/-- The charge hypothesis follows by selecting a shortest equation
in any current system of size at most M. -/
theorem minimum {s : Sys} {t : Nat} (cap : size s ≤ M)
    (smallest : ∀ e ∈ s, t ≤ e.1.length + e.2.length) :
    (t+1) * s.length ≤ M := by
  suffices h : (t+1) * s.length ≤ size s from Nat.le_trans h cap
  clear cap
  induction s with
  | nil => simp
  | cons e s ih =>
    have h := ih (fun a ha => smallest a (List.mem_cons_of_mem e ha))
    have he := smallest e (List.mem_cons_self ..)
    rw [List.length_cons, Nat.mul_succ]
    simp only [size, List.length_cons, List.map_cons, List.sum_cons] at h ⊢
    omega

private theorem charge_sq {t c : Nat} (small : (t+1) * (q+1) ≤ M)
    (cost : c ≤ K * (t+1)^p) (hp : 2 ≤ p) :
    c * ((q+1) * (q+1)) ≤ K * M^p := by
  have h : (q+1)^2 ≤ (q+1)^p := Nat.pow_le_pow_right (by omega) hp
  rw [Nat.pow_two] at h
  calc
    _ ≤ (K * (t+1)^p) * (q+1)^p := Nat.mul_le_mul cost h
    _ = K * ((t+1) * (q+1))^p := by rw [Nat.mul_assoc, Nat.mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left K (Nat.pow_le_pow_left small p)

/-- If c ≤ floor(Z / (q+1)^2), it fits in the difference of two
successive reciprocal budgets. All divisions are natural-number floors. -/
private theorem reciprocal {c Z : Nat} (hq : 0 < q) (h : c * ((q+1)*(q+1)) ≤ Z) :
    c + Z / (q+1) ≤ Z / q := by
  have small : c * (q+1) ≤ Z / (q+1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_assoc]
    exact h
  have mul := Nat.div_mul_le_self Z (q+1)
  rw [Nat.mul_succ] at small mul
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul]
  omega

private theorem telescoping (h : Schedule M K p q n) (hp : 2 ≤ p) :
    n + (K * M^p) / q ≤ 2 * (K * M^p) := by
  induction h with
  | done => simp
  | @select q n c t small cost rest ih =>
    have cap := charge_sq small cost hp
    by_cases hq : q = 0
    · subst q
      cases rest
      simp only [Nat.zero_add, Nat.mul_one, Nat.div_one, Nat.add_zero] at cap ⊢
      omega
    · have := reciprocal (Nat.pos_of_ne_zero hq) cap
      omega

/-- In this size convention each remaining equation contributes a unit
even before its symbols are counted, yielding the tighter estimate. -/
theorem tight_bound (h : Schedule M K p q n) (hp : 2 ≤ p) :
    n ≤ 2 * K * M^p := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_add_right _ _) (telescoping h hp)

theorem bound (h : Schedule M K p q n) (hp : 2 ≤ p) :
    n ≤ 2 * K * (2*M)^p :=
  Nat.le_trans (h.tight_bound hp)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) p))

end Schedule

/-- Quantitative part of Lemma 6, conditional on the per-equation
decomposition. Neither a solution nor any upper bound on H is assumed. -/
theorem short_of_schedule {s : Sys} {K p n : Nat}
    (r : Pieces s n) (sch : Schedule (size s) K p s.length n) (hp : 2 ≤ p) :
    ∃ h, Solves h s ∧ 1 + H h s ≤ 2 ^ (2 * K * (size s) ^ p) := by
  obtain ⟨h,sol,cap⟩ := restore r
  exact ⟨h,sol,Nat.le_trans cap (Nat.pow_le_pow_right (by decide) (sch.tight_bound hp))⟩

end Qwe.Signed
