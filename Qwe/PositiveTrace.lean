import Qwe.Rauzy
import Qwe.PositiveWord

/-! Signed positive wins as rotations of entire cells. Directed gaps and
reference signs travel with the cells, including those of negative losers.
Each row has the same set of active (positive) names throughout. -/
namespace Qwe.Rauzy.Plus

inductive Spin : Row → Row → Row → Prop where
  | take {x y z : Cell} {w a c : Row}
      (diff : x.name ≠ y.name) (same : z.name = x.name) (sign : z.sign = x.sign) :
      Spin (x::w) (y :: (a ++ z :: c)) (a ++ y :: z :: c)

inductive Trace : Row → Row → List Bool → Row → Row → Prop where
  | nil (u v : Row) : Trace u v [] u v
  | top {u v t w z : Row} {ds : List Bool} (one : Spin u v t) (rest : Trace u t ds w z) :
      Trace u v (false::ds) w z
  | bottom {u v t w z : Row} {ds : List Bool} (one : Spin v u t) (rest : Trace t v ds w z) :
      Trace u v (true::ds) w z

/-- All occurrences with the given name agree in sign exactly when active. -/
def Palette (act : Nat → Bool) (u v : Row) : Prop :=
  ∀ x ∈ u, ∀ y ∈ v, x.name = y.name → (x.sign = y.sign ↔ act x.name = true)

def Ready (act : Nat → Bool) (u : Row) : Prop := ∃ x t, u = x :: t ∧ act x.name = true

def Solid (ds : List Bool) := ∃ b, ∀ d ∈ ds, d = b

variable {x y : Cell} {a u v t w z l m : Row} {act : Nat → Bool} {ds es : List Bool}

theorem Spin.perm (h : Spin u v t) : v.Perm t := by
  cases h
  exact List.perm_middle.symm

theorem Palette.swap (p : Palette act u v) : Palette act v u := by
  intro x hx y hy e
  rw [e,eq_comm]
  exact p _ hy _ hx e.symm

theorem Palette.perm (p : Palette act u v) (i : u.Perm w) (j : v.Perm z) : Palette act w z :=
  fun _ h _ g e => p _ (i.mem_iff.mpr h) _ (j.mem_iff.mpr g) e

theorem Spin.ready (h : Spin u v t) (p : Palette act u v) : Ready act u := by
  cases h with
  | @take x y z w a c diff same sign =>
    exact ⟨x,w,rfl,(p x (List.mem_cons_self ..) z (by simp) same.symm).mp sign.symm⟩

theorem Trace.perm (r : Trace u v ds w z) : u.Perm w ∧ v.Perm z := by
  induction r with
  | nil => exact ⟨.rfl,.rfl⟩
  | top h _ ih => exact ⟨ih.1,h.perm.trans ih.2⟩
  | bottom h _ ih => exact ⟨h.perm.trans ih.1,ih.2⟩

theorem Trace.swap (r : Trace u v ds w z) : Trace v u (ds.map Bool.not) z w := by
  induction r with
  | nil => exact .nil _ _
  | top h _ ih => exact .bottom h ih
  | bottom h _ ih => exact .top h ih

theorem Trace.append (r : Trace u v ds w z) (q : Trace w z es l m) :
    Trace u v (ds ++ es) l m := by
  induction r with
  | nil => exact q
  | top h _ ih => exact .top h (ih q)
  | bottom h _ ih => exact .bottom h (ih q)


theorem solid_nil : Solid [] := ⟨false,by simp⟩

private theorem init_top (r : Trace u v ds w z) (p : Palette act u v) (ready : Ready act u) :
    (∀ d ∈ ds, d = false) ∨
    ∃ s a b, Trace u v a u s ∧ Trace u s b w z ∧ Ready act s ∧ (∀ d ∈ a, d = false) := by
  induction r with
  | nil => exact .inl (by simp)
  | @top u v t w z ds h r ih =>
    rcases ih (p.perm .rfl h.perm) ready with f | ⟨s,a,b,q,tail,g,k⟩
    · exact .inl (fun d hd => (List.mem_cons.mp hd).elim id (f d))
    · exact .inr ⟨s,_,b,.top h q,tail,g,fun d hd => (List.mem_cons.mp hd).elim id (k d)⟩
  | bottom h r _ =>
    exact .inr ⟨_,[],_,.nil _ _,.bottom h r,h.ready p.swap,by simp⟩

/-- The incomplete initial stretch, if present, has one winning row. -/
theorem Trace.initial (r : Trace u v ds w z) (p : Palette act u v) :
    Solid ds ∨
    ∃ i j a b, Trace u v a i j ∧ Trace i j b w z ∧ Ready act i ∧ Ready act j ∧ Solid a := by
  by_cases top : Ready act u
  · rcases init_top r p top with all | ⟨s,a,b,q,tail,g,k⟩
    · exact .inl ⟨false,all⟩
    · exact .inr ⟨_,_,a,b,q,tail,top,g,false,k⟩
  by_cases bot : Ready act v
  · rcases init_top r.swap p.swap bot with all | ⟨s,a,b,q,tail,g,k⟩
    · exact .inl ⟨true,fun d h => by
        have e := all (!d) (List.mem_map_of_mem h)
        simpa using e⟩
    · refine .inr ⟨_,_,_,_,q.swap,tail.swap,g,bot,true,?_⟩
      intro d h
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
      rw [k i m]
      rfl
  cases r with
  | nil => exact .inl solid_nil
  | top h _ => exact False.elim (top (h.ready p))
  | bottom h _ => exact False.elim (bot (h.ready p.swap))

private theorem no_checkpoint {ds : List Bool} (r : Trace u v ds w z) (p : Palette act u v)
    (start : ¬ (Ready act u ∧ Ready act v)) (flags : Solid ds)
    (h : Ready act u) : ∀ d ∈ ds, d = false := by
  cases r with
  | nil => simp
  | top =>
    obtain ⟨b,k⟩ := flags
    have first := k _ (List.mem_cons_self ..)
    exact fun _ m => (k _ m).trans first.symm
  | bottom one _ => exact False.elim (start ⟨h,one.ready p.swap⟩)

private theorem last_checkpoint (r : Trace u v ds w z) (p : Palette act u v) :
    (Solid ds ∧ ¬ (Ready act u ∧ Ready act v)) ∨
    ∃ i j a b, Trace u v a i j ∧ Trace i j b w z ∧ Ready act i ∧ Ready act j ∧ Solid b := by
  induction r with
  | nil u v =>
    by_cases e : Ready act u ∧ Ready act v
    · exact .inr ⟨_,_,[],[],.nil _ _,.nil _ _,e.1,e.2,solid_nil⟩
    · exact .inl ⟨solid_nil,e⟩
  | @top u v t w z ds h r ih =>
    have px := p.perm .rfl h.perm
    rcases ih px with ⟨solid,no⟩ | ⟨i,j,a,b,q,s,e,f,k⟩
    · have k := no_checkpoint r px no solid (h.ready p)
      have all : Solid (false::ds) := ⟨false,fun d hd => (List.mem_cons.mp hd).elim id (k d)⟩
      by_cases e : Ready act u ∧ Ready act v
      · exact .inr ⟨_,_,[],_,.nil _ _,.top h r,e.1,e.2,all⟩
      · exact .inl ⟨all,e⟩
    · exact .inr ⟨i,j,_,b,.top h q,s,e,f,k⟩
  | @bottom u v t w z ds h r ih =>
    have px := p.perm h.perm .rfl
    rcases ih px with ⟨solid,no⟩ | ⟨i,j,a,b,q,s,e,f,k⟩
    · have k : ∀ d ∈ ds, d = true := by
        cases r with
        | nil => simp
        | bottom =>
          obtain ⟨b,k⟩ := solid
          have first := k _ (List.mem_cons_self ..)
          exact fun _ m => (k _ m).trans first.symm
        | top one _ => exact False.elim (no ⟨one.ready px,h.ready p.swap⟩)
      have all : Solid (true::ds) := ⟨true,fun d hd => (List.mem_cons.mp hd).elim id (k d)⟩
      by_cases e : Ready act u ∧ Ready act v
      · exact .inr ⟨_,_,[],_,.nil _ _,.bottom h r,e.1,e.2,all⟩
      · exact .inl ⟨all,e⟩
    · exact .inr ⟨i,j,_,b,.bottom h q,s,e,f,k⟩

theorem Trace.final (r : Trace u v ds w z) (p : Palette act u v)
    (i : Ready act u) (j : Ready act v) :
    ∃ a b l m, Trace u v l a b ∧ Trace a b m w z ∧ Ready act a ∧ Ready act b ∧ Solid m :=
  (last_checkpoint r p).resolve_left fun e => e.2 ⟨i,j⟩


private def insert (x : Nat) (y : Cell) : Row → Row
  | [] => []
  | z::v => if x = z.name then y :: z :: v else z :: insert x y v

private theorem insert_aux {p : Row} {e : Cell} (nd : (names (p ++ e :: t)).Nodup) :
    insert e.name y (p ++ e :: t) = p ++ y :: e :: t := by
  induction p with
  | nil => simp [insert]
  | cons c p ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have ne : e.name ≠ c.name := fun eq => no (List.mem_map.mpr ⟨e,by simp,eq⟩)
    rw [List.cons_append,insert,ite_eq_right ne,ih tail]
    rfl

private theorem rotate_eq (s : Spin (x::u) (y::v) w) (nd : (names (y::v)).Nodup) :
    w = insert x.name y v := by
  cases s with
  | take _ same _ =>
    rw [← same,insert_aux (List.nodup_cons.mp nd).2]

theorem Spin.fixed (h : Spin u v t) (q : Spin u v w) (nd : (names v).Nodup) : t = w := by
  cases h with
  | take diff same sign =>
    exact (rotate_eq (u := []) (.take diff same sign) nd).trans (rotate_eq q nd).symm

private theorem spin_block {e : Cell} {p : Row}
    (same : e.name = x.name) (sign : e.sign = x.sign) (ne : x.name ≠ y.name) :
    Spin (x::u) (((y::p) ++ a) ++ e::t) ((p ++ (a ++ [y])) ++ e::t) := by
  simpa [List.append_assoc] using
    (Spin.take (a := p ++ a) (w := u) (c := t) ne same sign)

/-- One positive projected move lifts by rotating every cell of the
loser's block, with no change to any gap or sign. -/
theorem lift_block {e : Cell} {p : Row}
    (same : e.name = x.name) (sign : e.sign = x.sign) (free : ∀ y ∈ p, x.name ≠ y.name) :
    Trace (x::u) ((p ++ a) ++ e::t) (List.replicate p.length false)
      (x::u) ((a ++ p) ++ e::t) := by
  induction p generalizing a with
  | nil => simp; exact .nil _ _
  | cons y p ih =>
    rw [List.length_cons,List.replicate_succ]
    apply Trace.top (spin_block same sign (free _ (List.mem_cons_self ..)))
    simpa [List.append_assoc] using ih (a := a ++ [y]) (fun z m => free z (List.mem_cons_of_mem _ m))

/-- While the losing head is inactive, the row cannot win. If the
endpoint is again active, the rest of this block must be consumed. -/
private theorem force_tail {e : Cell} {p : Row}
    (same : e.name = x.name) (sign : e.sign = x.sign)
    (active : act x.name = true) (hidden : ∀ y ∈ p, act y.name = false)
    (nd : (names ((p ++ a) ++ e::t)).Nodup) (pal : Palette act (x::u) ((p ++ a) ++ e::t))
    (r : Trace (x::u) ((p ++ a) ++ e::t) ds w z) (endpt : Ready act z) :
    ∃ es, es.length ≤ ds.length ∧ Trace (x::u) ((a ++ p) ++ e::t) es w z := by
  induction p generalizing a ds with
  | nil =>
    simp only [List.append_nil,List.nil_append] at r ⊢
    exact ⟨_,Nat.le_refl _,r⟩
  | cons y p ih =>
    have no := hidden y (List.mem_cons_self ..)
    have closed : ¬Ready act (((y::p) ++ a) ++ e::t) := by
      intro h
      obtain ⟨i,v,m,f⟩ := h
      cases m
      exact Bool.false_ne_true (no.symm.trans f)
    have diff : x.name ≠ y.name := by intro eq; rw [eq,no] at active; contradiction
    cases r with
    | nil => exact False.elim (closed endpt)
    | bottom h _ => exact False.elim (closed (h.ready pal.swap))
    | top h r =>
      have turn := spin_block (u := u) (a := a) (p := p) (t := t) same sign diff
      rw [h.fixed turn nd] at r
      obtain ⟨es,small,tail⟩ := ih (a := a ++ [y])
        (fun j m => hidden _ (List.mem_cons_of_mem _ m))
        ((turn.perm.map Cell.name).nodup nd) (pal.perm .rfl turn.perm) r
      exact ⟨es,by simp; omega,by simpa [List.append_assoc] using tail⟩


theorem force_block {e : Cell} {p : Row}
    (same : e.name = x.name) (sign : e.sign = x.sign)
    (diff : x.name ≠ y.name) (active : act x.name = true)
    (hidden : ∀ y ∈ p, act y.name = false)
    (nd : (names (((y::p) ++ a) ++ e::t)).Nodup)
    (pal : Palette act (x::u) (((y::p) ++ a) ++ e::t))
    (r : Trace (x::u) (((y::p) ++ a) ++ e::t) (false::ds) w z) (endpt : Ready act z) :
    ∃ es, es.length ≤ ds.length ∧ Trace (x::u) ((a ++ (y::p)) ++ e::t) es w z := by
  cases r with
  | top h r =>
    have turn := spin_block (u := u) (a := a) (p := p) (t := t) same sign diff
    rw [h.fixed turn nd] at r
    obtain ⟨es,small,tail⟩ := force_tail (a := a ++ [y]) same sign active hidden
      ((turn.perm.map Cell.name).nodup nd) (pal.perm .rfl turn.perm) r endpt
    exact ⟨es,small,by simpa [List.append_assoc] using tail⟩

end Qwe.Rauzy.Plus
