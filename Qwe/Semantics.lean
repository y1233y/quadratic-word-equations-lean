import Qwe.Follows
import Qwe.Quadratic

/-!
# Satisfiability and Nielsen paths

Lemma 4 in Section 2.3, over the free monoid including the empty word.
The forward construction uses the pair consisting of the length of the
common word and the total number of symbols in the equation. No bound on
variable multiplicities is needed for this characterization.
-/

namespace Qwe

private theorem compareHeads {α : Type} {x y a b : List α}
    (h : x ++ a = y ++ b) :
    (∃ z, x = y ++ z) ∨ (∃ z, y = x ++ z) := by
  induction x generalizing y with
  | nil => exact .inr ⟨y, rfl⟩
  | cons c x ih =>
    cases y with
    | nil => exact .inl ⟨c :: x, rfl⟩
    | cons d y =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      rcases ih ht with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact .inl ⟨z, rfl⟩
      · exact .inr ⟨z, rfl⟩

private theorem eval_cons (h : Val) (a : Sym) (u : Word) :
    eval h (a :: u) = image h a ++ eval h u := by
  simp [eval]

private theorem image_put_of_ne {x : Nat} {a : Sym} (h : Val) (z : List Nat)
    (hne : a ≠ .var x) : image (put h x z) a = image h a := by
  cases a with
  | con => rfl
  | var i =>
    have hix : i ≠ x := by
      intro eq
      exact hne (congrArg Sym.var eq)
    simp [image, put, hix]

private theorem put_put (h : Val) (x : Nat) (z : List Nat) :
    put (put h x z) x (h x) = h := by
  funext i
  by_cases hi : i = x <;> simp [put, hi]

/-- Evaluating a syntactic substitution is the same as updating the valuation. -/
theorem eval_subst (h : Val) (x : Nat) (t u : Word) :
    eval h (subst x t u) =
      eval (fun i => if i = x then eval h t else h i) u := by
  change eval h (subst x t u) = eval (put h x (eval h t)) u
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [eval_cons (put h x (eval h t))]
    by_cases ha : a = .var x
    · rw [ha]
      have hs : subst x t (.var x :: u) = t ++ subst x t u := by simp [subst]
      rw [hs, ← ih]
      have hvar : image (put h x (eval h t)) (.var x) = eval h t := by simp [put, image]
      rw [hvar]
      simp [eval, List.flatMap_append]
    · have hs : subst x t (a :: u) = a :: subst x t u := by simp [subst, ha]
      rw [hs, eval_cons, ih, image_put_of_ne h _ ha]

private theorem eval_replace (h : Val) (x : Nat) (t u : Word) :
    eval h (subst x t u) = eval (put h x (eval h t)) u := eval_subst h x t u

private theorem undo_erase {h : Val} {x : Nat} {u v : Word}
    (hs : eval h (erase x u) = eval h (erase x v)) :
    Sat (.var x :: u, v) := by
  refine ⟨put h x [], ?_⟩
  unfold erase at hs
  rw [eval_replace, eval_replace] at hs
  change eval (put h x []) (.var x :: u) = eval (put h x []) v
  rw [eval_cons]
  have hx : image (put h x []) (.var x) = [] := by simp [put, image]
  rw [hx, List.nil_append]
  exact hs

private theorem undo_extend {h : Val} {x : Nat} {y : Sym} {u v : Word}
    (hne : y ≠ .var x)
    (hs : eval h (.var x :: ext x y u) = eval h (ext x y v)) :
    Sat (.var x :: u, y :: v) := by
  let g := put h x (eval h [y, .var x])
  have hx : image g (.var x) = image h y ++ h x := by
    simp [g, put, image, eval]
  have hy : image g y = image h y := image_put_of_ne h _ hne
  unfold ext at hs
  rw [eval_cons, eval_replace, eval_replace] at hs
  change h x ++ eval g u = eval g v at hs
  refine ⟨g, ?_⟩
  change eval g (.var x :: u) = eval g (y :: v)
  rw [eval_cons, eval_cons, hx, hy, List.append_assoc, hs]

private theorem sat_swap {u v : Word} (hs : Sat (u, v)) : Sat (v, u) := by
  obtain ⟨h, eq⟩ := hs
  exact ⟨h, Eq.symm eq⟩

/-- A solution lifts backward through any legal rule. -/
theorem step_sound {e f : Eqn} : Step e f → Sat f → Sat e := by
  rintro st ⟨h, hs⟩
  unfold Solves at hs
  cases st with
  | eraseL => exact undo_erase hs
  | eraseR => exact sat_swap (undo_erase (Eq.symm hs))
  | cancel =>
    refine ⟨h, ?_⟩
    simp only [Solves, eval_cons]
    exact congrArg (_ ++ ·) hs
  | extendL hne => exact undo_extend hne hs
  | extendR hne => exact sat_swap (undo_extend hne (Eq.symm hs))

theorem steps_sound {e f : Eqn} (path : Steps e f) : Sat f → Sat e := by
  induction path with
  | refl => exact id
  | cons step _ ih => exact fun hf => step_sound step (ih hf)

/-- A legal first step that follows the valuation and decreases the
    lexicographic measure (common-word length, equation size). -/
def Progress (h : Val) (u v : Word) : Prop :=
  ∃ (f : Eqn) (g : Val), Step (u, v) f ∧ Solves g f ∧ Good h (u,v) g f ∧
    ((eval g f.1).length < (eval h u).length ∨
      (eval g f.1).length = (eval h u).length ∧ size f < size (u, v))

private theorem Progress.flip {h : Val} {u v : Word}
    (p : Progress h u v) (hs : eval h u = eval h v) : Progress h v u := by
  obtain ⟨⟨a, b⟩, g, st, hg, good, drop⟩ := p
  change eval g a = eval g b at hg
  refine ⟨(b,a), g, st.flip, hg.symm, good.flip, ?_⟩
  simp only [size, ← hs, ← hg] at drop ⊢
  omega

private theorem progress_erase {h : Val} {x : Nat} {u v : Word}
    (hx : h x = []) (hs : eval h (.var x :: u) = eval h v) :
    Progress h (.var x :: u) v := by
  have he (w : Word) : eval h (erase x w) = eval h w := by
    have hu : put h x [] = h := by
      funext i
      by_cases hi : i = x <;> simp [put, hi, hx]
    rw [erase, eval_replace]
    change eval (put h x []) w = eval h w
    rw [hu]
  have hu : eval h (.var x :: u) = eval h u := by simp [eval_cons, image, hx]
  refine ⟨(erase x u, erase x v), h, .eraseL, ?_, .eraseL hx, .inr ⟨?_, ?_⟩⟩
  · change eval h (erase x u) = eval h (erase x v)
    rw [he, he, ← hu, hs]
  · simp only [he, hu]
  · simp only [size, List.length_cons]
    have a := erase_len x u
    have b := erase_len x v
    omega

private theorem progress_extend {h : Val} {x : Nat} {y : Sym} {u v : Word}
    (hne : y ≠ .var x) (hy : image h y ≠ [])
    (hs : eval h (.var x :: u) = eval h (y :: v))
    (z : List Nat) (hx : h x = image h y ++ z) :
    Progress h (.var x :: u) (y :: v) := by
  let g := put h x z
  have gx : g x = z := by simp [g, put]
  have gy : image g y = image h y := image_put_of_ne h _ hne
  have he (w : Word) : eval g (ext x y w) = eval h w := by
    have ge : eval g [y, .var x] = h x := by
      rw [eval_cons, eval_cons, gy]
      change image h y ++ (g x ++ []) = h x
      rw [gx, List.append_nil, hx]
    rw [ext, eval_replace, ge, put_put]
  have ht : z ++ eval h u = eval h v := by
    rw [eval_cons, eval_cons] at hs
    change h x ++ eval h u = image h y ++ eval h v at hs
    rw [hx, List.append_assoc] at hs
    exact List.append_cancel_left hs
  have hl : eval g (.var x :: ext x y u) = eval h v := by
    rw [eval_cons, he]
    change g x ++ eval h u = eval h v
    rw [gx, ht]
  refine ⟨(.var x :: ext x y u, ext x y v), g, .extendL hne, ?_, .extendL hne hy hx, .inl ?_⟩
  · exact hl.trans (he v).symm
  · change (eval g (.var x :: ext x y u)).length < (eval h (.var x :: u)).length
    rw [hl, hs, eval_cons, List.length_append]
    have : (image h y).length ≠ 0 := by simpa using hy
    omega

private theorem progress_con {h : Val} {x a : Nat} {u v : Word}
    (hx : h x ≠ []) (hs : eval h (.var x :: u) = eval h (.con a :: v)) :
    Progress h (.var x :: u) (.con a :: v) := by
  cases eq : h x with
  | nil => exact False.elim (hx eq)
  | cons c z =>
    have eq' : c = a := by
      have ht := hs
      simp only [eval_cons, image, eq, List.cons_append, List.cons.injEq] at ht
      exact ht.1
    subst c
    exact progress_extend (by simp) (by simp [image]) hs z eq

private theorem progress_empty {h : Val} {x : Sym} {u : Word}
    (hs : eval h (x :: u) = eval h []) : Progress h (x :: u) [] := by
  cases x with
  | con a =>
    simp [eval, image] at hs
  | var i =>
    have he : h i ++ eval h u = [] := hs
    have hi : h i = [] := (List.append_eq_nil_iff.mp he).1
    exact progress_erase hi hs

private theorem progress_pair {h : Val} {x y : Sym} {u v : Word}
    (hs : eval h (x :: u) = eval h (y :: v)) :
    Progress h (x :: u) (y :: v) := by
  by_cases hx : image h x = []
  · cases x with
    | con => simp [image] at hx
    | var i => exact progress_erase hx hs
  by_cases hy : image h y = []
  · cases y with
    | con => simp [image] at hy
    | var j => exact Progress.flip (progress_erase hy hs.symm) hs.symm
  by_cases he : x = y
  · subst y
    rw [eval_cons, eval_cons] at hs
    have hsol : eval h u = eval h v := List.append_cancel_left hs
    refine ⟨(u,v), h, .cancel, hsol, .cancel hx, ?_⟩
    simp only [size, eval_cons, List.length_append, List.length_cons]
    omega
  cases x with
  | con a =>
    cases y with
    | con b =>
      simp only [eval_cons, image, List.cons_append, List.cons.injEq] at hs
      exact False.elim (he (congrArg Sym.con hs.1))
    | var j => exact Progress.flip (progress_con hy hs.symm) hs.symm
  | var i =>
    cases y with
    | con b => exact progress_con hx hs
    | var j =>
      have ht : h i ++ eval h u = h j ++ eval h v := hs
      rcases compareHeads ht with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact progress_extend (Ne.symm he) hy hs z hz
      · exact Progress.flip (progress_extend he hx hs.symm z hz) hs.symm

theorem progress {h : Val} {e : Eqn} (hs : Solves h e) (he : e ≠ ([], [])) :
    Progress h e.1 e.2 := by
  rcases e with ⟨_ | ⟨x,u⟩, _ | ⟨y,v⟩⟩
  · exact False.elim (he rfl)
  · exact Progress.flip (progress_empty (Eq.symm hs)) (Eq.symm hs)
  · exact progress_empty hs
  · exact progress_pair hs

/-- A path following a solution (§§2.3 and 3.2). Each state carries its
solution. An ordinary step cannot turn a nonempty image into an empty
one. In a tie, the extension and the erasure of its winner are consecutive
steps, with the intermediate solution recorded explicitly. -/
inductive FollowPath : Val → Eqn → Prop where
  | done (h : Val) : FollowPath h ([], [])
  | next {h g : Val} {e f : Eqn} (src : Solves h e)
      (s : Step e f) (good : Good h e g f)
      (keep : ∀ i, h i ≠ [] → g i ≠ []) (tail : FollowPath g f) : FollowPath h e
  | tieL {h : Val} {x : Nat} {y : Sym} {u v : Word}
      (src : Solves h (.var x :: u, y :: v)) (ne : y ≠ .var x)
      (pos : image h y ≠ []) (tie : h x = image h y)
      (mid : Solves (put h x []) (.var x :: ext x y u, ext x y v))
      (tail : FollowPath (put h x []) (erase x (ext x y u),erase x (ext x y v))) :
      FollowPath h (.var x :: u,y :: v)
  | tieR {h : Val} {x : Nat} {y : Sym} {u v : Word}
      (src : Solves h (y :: u, .var x :: v)) (ne : y ≠ .var x)
      (pos : image h y ≠ []) (tie : h x = image h y)
      (mid : Solves (put h x []) (ext x y u, .var x :: ext x y v))
      (tail : FollowPath (put h x []) (erase x (ext x y u),erase x (ext x y v))) :
      FollowPath h (y :: u,.var x :: v)

/-- Count the extension and the forced erasure as separate steps, so
the erasure still separates the size-preserving segments in §3.2. -/
@[elab_as_elim]
theorem FollowPath.steps {P : ∀ h e, FollowPath h e → Prop} {h : Val} {e : Eqn}
    (tr : FollowPath h e) (done : ∀ h, P h ([],[]) (.done h))
    (next : ∀ {h g : Val} {e f : Eqn} {here : FollowPath h e} {there : FollowPath g f},
      Step e f → Good h e g f → Solves h e → P g f there → P h e here) :
    P h e tr := by
  induction tr with
  | done h => exact done h
  | next src st good _ _ ih => exact next st good src ih
  | @tieL h x y u v src ne pos tie mid tail ih =>
    have empty : put h x [] x = [] := by simp [put]
    have rest := FollowPath.next mid .eraseL (.eraseL empty) (fun _ => id) tail
    exact next (there := rest) (.extendL ne) (.extendL (z := []) ne pos (by simpa using tie)) src
      (next .eraseL (.eraseL empty) mid ih)
  | @tieR h x y u v src ne pos tie mid tail ih =>
    have empty : put h x [] x = [] := by simp [put]
    have rest := FollowPath.next mid .eraseR (.eraseR empty) (fun _ => id) tail
    exact next (there := rest) (.extendR ne) (.extendR (z := []) ne pos (by simpa using tie)) src
      (next .eraseR (.eraseR empty) mid ih)

theorem FollowPath.solves {h : Val} {e : Eqn} (tr : FollowPath h e) : Solves h e := by
  cases tr with
  | done => rfl
  | next src | tieL src | tieR src => exact src

/-- A tie consumes the whole winner. Do the compulsory next erasure
before the general rule can select either of the new heads. -/
theorem erase_tied_winner {h : Val} {x : Nat} {u v : Word} (empty : h x = [])
    (sol : Solves h (.var x :: u,v)) :
    Solves h (erase x u,erase x v) ∧
    eval h (erase x u) = eval h (.var x :: u) ∧ eval h (erase x v) = eval h v ∧
    size (erase x u,erase x v) ≤ size (.var x :: u,v) := by
  have keep (l : Word) : eval h (erase x l) = eval h l := by
    have id : put h x [] = h := by
      funext i; by_cases e : i = x <;> simp [put,e,empty]
    rw [erase,eval_replace]
    change eval (put h x []) l = _
    rw [id]
  have left : eval h (erase x u) = eval h (.var x :: u) := by
    rw [keep,eval_cons]; simp [image,empty]
  refine ⟨left.trans (sol.trans (keep v).symm),left,keep v,?_⟩
  simp only [size,List.length_cons]
  have := erase_len x u
  have := erase_len x v
  omega

private theorem keep_nonempty {h : Val} {x : Nat} {z : List Nat} (nz : z ≠ []) :
    ∀ i, h i ≠ [] → put h x z i ≠ [] := by
  intro i ni
  by_cases eq : i = x <;> simp [put,eq,nz,ni]

theorem follow_next {h g : Val} {e f : Eqn} (src : Solves h e) (st : Step e f)
    (good : Good h e g f) (sol : Solves g f)
    (cont : ∀ j : Eqn, Solves g j → eval g j.1 = eval g f.1 → size j ≤ size f → FollowPath g j) :
    FollowPath h e := by
  cases good with
  | @extendL x y u v z ne pos hx =>
    by_cases tie : z = []
    · subst z
      obtain ⟨s,a,_,b⟩ := erase_tied_winner (x := x) (by simp [put]) sol
      exact .tieL src ne pos (by simpa using hx) sol (cont _ s a b)
    exact .next src st (.extendL ne pos hx) (keep_nonempty tie) (cont _ sol rfl (Nat.le_refl _))
  | @extendR x y u v z ne pos hx =>
    by_cases tie : z = []
    · subst z
      obtain ⟨s,_,a,b⟩ := erase_tied_winner (h := put h x []) (x := x)
        (u := ext x y v) (v := ext x y u) (by simp [put]) (Eq.symm sol)
      refine .tieR src ne pos (by simpa using hx) sol (cont _ (Eq.symm s) a ?_)
      simp only [size] at b ⊢
      omega
    exact .next src st (.extendR ne pos hx) (keep_nonempty tie) (cont _ sol rfl (Nat.le_refl _))
  | eraseL empty => exact .next src st (.eraseL empty) (fun _ => id) (cont _ sol rfl (Nat.le_refl _))
  | eraseR empty => exact .next src st (.eraseR empty) (fun _ => id) (cont _ sol rfl (Nat.le_refl _))
  | cancel pos => exact .next src st (.cancel pos) (fun _ => id) (cont _ sol rfl (Nat.le_refl _))

theorem follow_solution {e : Eqn} {h : Val} (hs : Solves h e) : FollowPath h e := by
  suffices aux : ∀ m n (f : Eqn) (g : Val), Solves g f →
      (eval g f.1).length = m → size f = n → FollowPath g f from
    aux _ _ e h hs rfl rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m outer =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n inner =>
      intro f g sol em en
      by_cases endpt : f = ([],[])
      · rw [endpt]
        exact .done _
      obtain ⟨f',g',st,hg,good,less⟩ := progress sol endpt
      change size f = n at en
      apply follow_next sol st good hg
      intro j sj eqj sizej
      have lenj := congrArg List.length eqj
      rcases less with lt | ⟨eq, lt⟩
      · exact outer _ (show (eval g' j.1).length < m by omega) _ j g' sj rfl rfl
      · change size f' < size f at lt
        exact inner _ (show size j < n by omega) j g' sj (lenj.trans (eq.trans em)) rfl

theorem solves_accept {e : Eqn} {h : Val} (hs : Solves h e) : Steps e ([],[]) := by
  have follow := follow_solution hs
  clear hs
  induction follow using FollowPath.steps with
  | done => exact .refl _
  | next step _ _ ih => exact .cons step ih

/-- Lemma 4. In fact the same qualitative equivalence holds without
    the quadratic restriction; no quantitative path bound is asserted here. -/
theorem sat_iff_accept (e : Eqn) : Sat e ↔ Steps e ([], []) := by
  constructor
  · rintro ⟨h,sol⟩
    exact solves_accept sol
  · intro path
    exact steps_sound path ⟨fun _ => [], rfl⟩

/-! ### Restriction to a finite alphabet

The ambient alphabet of the valuation is Nat, but an assignment may
always be restricted to the supplied alphabet by deleting other letters.
This operation preserves the equation and never increases image lengths.
-/

/-- Every constant appearing in the input belongs to the supplied alphabet. -/
def AlphabetOn (A : List Nat) (e : Eqn) : Prop :=
  ∀ c, Sym.con c ∈ e.1 ++ e.2 → c ∈ A

def SatOver (A : List Nat) (e : Eqn) : Prop :=
  ∃ h, Solves h e ∧ ∀ x c, c ∈ h x → c ∈ A

def restrictVal (A : List Nat) (h : Val) : Val :=
  fun x => (h x).filter (fun c => decide (c ∈ A))

theorem eval_restrictVal (A : List Nat) (h : Val) (u : Word)
    (ha : ∀ c, Sym.con c ∈ u → c ∈ A) :
    eval (restrictVal A h) u = (eval h u).filter (fun c => decide (c ∈ A)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have hu : ∀ c, Sym.con c ∈ u → c ∈ A := fun c hc => ha c (List.mem_cons_of_mem a hc)
    rw [eval_cons, eval_cons, List.filter_append, ih hu]
    cases a with
    | var x => rfl
    | con c =>
      have hc := ha c (by simp)
      simp [image, hc]

theorem alphabet_restriction {A : List Nat} {h : Val} {e : Eqn}
    (ha : AlphabetOn A e) (hs : Solves h e) :
    Solves (restrictVal A h) e ∧
      (∀ x c, c ∈ restrictVal A h x → c ∈ A) ∧
      (∀ x, (restrictVal A h x).length ≤ (h x).length) ∧
      (eval (restrictVal A h) e.1).length ≤ (eval h e.1).length := by
  have hl := eval_restrictVal A h e.1 (fun c hc => ha c (List.mem_append_left e.2 hc))
  have hr := eval_restrictVal A h e.2 (fun c hc => ha c (List.mem_append_right e.1 hc))
  refine ⟨?_, ?_, fun x => List.length_filter_le _ _, ?_⟩
  · unfold Solves at hs ⊢
    rw [hl, hr, hs]
  · intro x c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  · rw [hl]
    exact List.length_filter_le _ _

theorem satOver_iff_sat {A : List Nat} {e : Eqn} (ha : AlphabetOn A e) :
    SatOver A e ↔ Sat e := by
  constructor
  · rintro ⟨h,sol,_⟩
    exact ⟨h,sol⟩
  · rintro ⟨h,sol⟩
    obtain ⟨hs,hletters,_⟩ := alphabet_restriction ha sol
    exact ⟨restrictVal A h, hs, hletters⟩

/-- Lemma 4 with the alphabet explicitly supplied as a finite list. -/
theorem satOver_iff_accept {A : List Nat} {e : Eqn} (ha : AlphabetOn A e) :
    SatOver A e ↔ Steps e ([], []) := (satOver_iff_sat ha).trans (sat_iff_accept e)

end Qwe
