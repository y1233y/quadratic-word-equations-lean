import Qwe.Systems

/-! §4.4. Walks of a partial injection. The finite support may have
unused cycles. Source walks terminate, are disjoint, and read the
same word on both rows if the local occurrence rules hold. -/
namespace Qwe.Recover

structure Links where
  points : List Nat
  next : Nat → Option Nat
  closed : ∀ {x y}, x ∈ points → next x = some y → y ∈ points
  unique : ∀ {x y z}, x ∈ points → y ∈ points → next x = some z → next y = some z → x = y

variable (f : Links)
def Source (x : Nat) : Prop := x ∈ f.points ∧ ∀ y ∈ f.points, f.next y ≠ some x

inductive At (x : Nat) : Nat → Nat → Prop where
  | start : At x 0 x
  | step {n a b : Nat} : At x n a → f.next a = some b → At x (n+1) b

/-- List the first k points, stopping as soon as the map is undefined. -/
def walk : Nat → Option Nat → List Nat
  | 0, _ => []
  | _+1, none => []
  | k+1, some a => a :: walk k (f.next a)

def Finished : Option Nat → List Nat → Prop
  | none, [] => True
  | some a, b :: vs => a = b ∧ Finished (f.next a) vs
  | _, _ => False

variable {f} {a b x y z i j : Nat}

theorem At.mem (p : At f a i x) (ha : Source f a) : x ∈ f.points := by
  induction p with
  | start => exact ha.1
  | step _ h ih => exact f.closed ih h

theorem meet (ha : Source f a) (hb : Source f b) (p : At f a i z) (q : At f b j z) :
    a = b ∧ i = j := by
  induction p generalizing j with
  | start =>
    cases q with
    | start => exact ⟨rfl,rfl⟩
    | step prev last => exact False.elim (ha.2 _ (prev.mem hb) last)
  | step prev last ih =>
    cases q with
    | start => exact False.elim (hb.2 _ (prev.mem ha) last)
    | step prev' last' =>
      have eq := f.unique (prev.mem ha) (prev'.mem hb) last last'
      cases eq
      obtain ⟨h,k⟩ := ih prev'
      exact ⟨h,congrArg Nat.succ k⟩

private theorem At.prepend (p : At f b i z) (n : f.next a = some b) :
    At f a (i+1) z := by
  induction p with
  | start => exact .step .start n
  | step _ h ih => exact .step ih h

private theorem point (f : Links) (a k i : Nat) (h : i < (walk f k (some a)).length) :
    At f a i (walk f k (some a))[i] := by
  induction k generalizing i a with
  | zero => simp [walk] at h
  | succ k ih =>
    cases i with
    | zero => exact .start
    | succ i =>
      simp only [walk,List.length_cons,Nat.succ_lt_succ_iff] at h
      simp only [walk,List.getElem_cons_succ]
      have aux (o : Option Nat) (eq : f.next a = o) (h : i < (walk f k o).length) :
          At f a (i+1) (walk f k o)[i] := by
        cases o with
        | none => cases k <;> simp [walk] at h
        | some b => exact (ih b i h).prepend eq
      exact aux _ rfl h

theorem no_cycle (ha : Source f a) (k : Nat) : (walk f k (some a)).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  exact (meet ha ha (point f a k i hi) (eq.symm ▸ point f a k j hj)).2

private theorem visited {k : Nat} (m : z ∈ walk f k (some a)) : ∃ i, At f a i z := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
  exact ⟨i,point f a k i hi⟩

theorem disjoint (ha : Source f a) (hb : Source f b) (ne : a ≠ b) {k l : Nat}
    (u : z ∈ walk f k (some a)) (v : z ∈ walk f l (some b)) : False := by
  obtain ⟨_,p⟩ := visited u
  obtain ⟨_,q⟩ := visited v
  exact ne (meet ha hb p q).1

private theorem small {k : Nat} (f : Links) (start : Option Nat)
    (le : (walk f k start).length < k) : Finished f start (walk f k start) := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    cases start with
    | none => trivial
    | some a => exact ⟨rfl, ih _ (Nat.lt_of_succ_lt_succ le)⟩

/-- In particular the edge map g always gives a finite image for
a variable starting at an explicit left edge. -/
theorem terminates (ha : Source f a) :
    Finished f (some a) (walk f (f.points.length+1) (some a)) := by
  apply small
  apply Nat.lt_succ_of_le
  apply (no_cycle ha _).length_le_of_subset
  intro z m
  obtain ⟨_,p⟩ := visited m
  exact p.mem ha


/-- Read a finite block and leave the next point unconsumed. -/
inductive Block (f : Links) (letter : Nat → Nat) : Option Nat → List Nat → Option Nat → Prop where
  | nil (p) : Block f letter p [] p
  | cons {a w q} (tail : Block f letter (f.next a) w q) :
      Block f letter (some a) (letter a :: w) q

/-- Per-occurrence condition: an image is read between its entry and exit.
The intermediate points are not required to be distinct in this definition. -/
inductive Reads (f : Links) (letter : Nat → Nat) (h : Val) : Option Nat → Word → Prop where
  | nil : Reads f letter h none []
  | cons {p q a u} (piece : Block f letter p (image h a) q)
      (tail : Reads f letter h q u) : Reads f letter h p (a::u)

/-- One distinct starting vertex per equation after preprocessing. -/
inductive Routed (f : Links) (letter : Nat → Nat) (h : Val) : System → List Nat → Prop where
  | nil : Routed f letter h [] []
  | cons {a e s starts} (ha : Source f a) (fresh : a ∉ starts)
      (left : Reads f letter h (some a) e.1) (right : Reads f letter h (some a) e.2)
      (tail : Routed f letter h s starts) :
      Routed f letter h (e::s) (a::starts)

variable {l : Nat → Nat} {p q : Option Nat} {s : System} {h : Val}
    {u : Word} {xs ys vs starts : List Nat}

theorem Block.join (r : Block f l p xs q) (t : Block f l q ys none) :
    Block f l p (xs ++ ys) none := by
  induction r with
  | nil => exact t
  | cons _ ih => exact .cons (ih t)

theorem Reads.read (r : Reads f l h p u) : Block f l p (eval h u) none := by
  induction r with
  | nil => exact .nil _
  | cons part _ ih => exact part.join ih

private theorem stopped {p : Option Nat} (d : Finished f p vs) :
    Block f l p (vs.map l) none := by
  induction vs generalizing p with
  | nil =>
    cases p with
    | none => exact .nil _
    | some => contradiction
  | cons a vs ih =>
    cases p with
    | none => contradiction
    | some x =>
      obtain ⟨rfl,m⟩ := (show x = a ∧ Finished f (f.next x) vs from d)
      exact .cons (ih m)

theorem Block.only (r : Block f l p xs q) (t : Block f l p ys none)
    (done : q = none) : xs = ys := by
  induction r generalizing ys with
  | nil => subst_vars; cases t; rfl
  | cons _ ih =>
    cases t with
    | cons v => exact congrArg (List.cons _) (ih v done)

def route (f : Links) (a : Nat) := walk f (f.points.length+1) (some a)

theorem Reads.forced (r : Reads f l h (some a) u) (ha : Source f a) :
    eval h u = (route f a).map l :=
  r.read.only (stopped (terminates ha)) rfl

theorem Routed.sources (r : Routed f l h s starts) (m : a ∈ starts) : Source f a := by
  induction r with
  | nil => contradiction
  | cons ha _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ha
    · exact ih m

theorem Routed.distinct (r : Routed f l h s starts) :
    (starts.flatMap (route f)).Nodup := by
  induction r with
  | nil => simp
  | cons ha fresh _ _ tail ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨no_cycle ha _,ih,?_⟩
    intro x mx y my same
    subst y
    obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp my
    exact disjoint ha (tail.sources hb) (fun e => fresh (e.symm ▸ hb)) mx hit

theorem Routed.size (r : Routed f l h s starts) :
    common h s = (starts.flatMap (route f)).length := by
  induction r with
  | nil => rfl
  | @cons a e s starts ha _ left _ _ ih =>
    change (eval h e.1).length + common h s = _
    rw [left.forced ha, List.length_map, ih, List.flatMap_cons, List.length_append]

theorem Routed.solution (r : Routed f l h s starts) : sysSolves h s := by
  induction r with
  | nil => simp [sysSolves]
  | cons ha _ left right _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact (left.forced ha).trans (right.forced ha).symm
    · exact ih _ m

/-- Only the local reading conditions are premises. The agreement of
the expanded rows and the global bound follow from the partial injection. -/
theorem recover (r : Routed f l h s starts) :
    sysSolves h s ∧ common h s ≤ f.points.length := by
  refine ⟨r.solution,?_⟩
  rw [r.size]
  apply r.distinct.length_le_of_subset
  intro x mx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp mx
  obtain ⟨_,hit⟩ := visited hx
  exact hit.mem (r.sources ha)

end Qwe.Recover
