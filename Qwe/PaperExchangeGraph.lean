import Qwe.PaperExchangeFive

/-! The graph of lifts of five-name exchanges in Appendix A.2.
An incidence is specified by the set J of pairs kept deleted and a
nonzero component on the remaining five names. Two vertices sharing
an incidence can exchange the one remaining pair in either direction.
The verification below checks every incidence for constancy of the
class, and a strictly descending spanning forest for connectivity. -/
namespace Qwe.PaperExchange

abbrev Pairs := List Nat

def apart (e f : Nat) := lo e != lo f && lo e != hi f && hi e != lo f && hi e != hi f

/-- Add edges in strictly decreasing order of their byte codes.
The outer bound is exclusive. This lists the partial matchings on
nonroot points, with no permutations or orientations repeated. -/
def candidates (n : Nat) : Nat → Nat → List Pairs
  | 0, _ => [[]]
  | d+1, bound =>
    ((edges n).filter fun e => decide (e < bound)).flatMap fun e =>
      (((candidates n d e).filter fun u => u.all (apart e)).map (e :: ·))

def spelled (n : Nat) : Nat → Nat → Pairs → Bool
  | 0, _, u => u.isEmpty
  | d+1, b, u =>
    match u with
    | [] => false
    | e::v => decide (e < b) && (edges n).contains e && v.all (apart e) && spelled n d e v

theorem spelled_iff {n d b : Nat} {u : Pairs} :
    spelled n d b u = true ↔ u ∈ candidates n d b := by
  induction d generalizing u b with
  | zero => cases u <;> simp [spelled,candidates]
  | succ d ih =>
    cases u with
    | nil => simp [spelled,candidates]
    | cons e v =>
      simp only [spelled,candidates, List.mem_flatMap,List.mem_map,List.mem_filter,
        List.cons.injEq,Bool.and_eq_true,List.contains_iff_mem]
      constructor
      · rintro ⟨⟨⟨small,edge⟩,away⟩,p⟩
        exact ⟨e,⟨edge,small⟩,v,⟨ih.mp p,away⟩,rfl,rfl⟩
      · rintro ⟨_,⟨edge,small⟩,_,⟨p,away⟩,rfl,rfl⟩
        exact ⟨⟨⟨small,edge⟩,away⟩,ih.mpr p⟩

/-- Canonical numbering on the five remaining names. The second
cycle, if present, starts at its least surviving point. -/
def fiveView (c : Board) (j : Pairs) : Nat × List Nat :=
  match contract c j with
  | none => (0,[])
  | some d =>
    let a := root d
    let k := a.length / 2
    if k = 5 then (k,a) else if k < 2 then (0,[]) else
    let hidden := joins j
    let start := ((List.range (2*c.n)).find? fun i =>
      atPt hidden i == 0 && !(a.contains i)).getD 0
    let p := a ++ circuit d.t d.b start 5 start
    if p.length = 10 then (k,p) else (0,[])

def fiveClass (k e : Nat) :=
  if k = 2 then five2.label e else if k = 3 then five3.label e else
  if k = 4 then five4.label e else if k = 5 then five5.label e else 0

def localEdge (p : List Nat) (e : Nat) := edge (p.idxOf (lo e)) (p.idxOf (hi e))

def incidence (c : Board) (u : Pairs) (e : Nat) : Pairs × Nat :=
  let j := u.erase e
  let v := fiveView c j
  (j, fiveClass v.1 (localEdge v.2 e))

def incidences (c : Board) (u : Pairs) :=
  (u.map (incidence c u)).filter fun p => p.2 != 0

/-- Consecutive edges in the exchange graph share one projection
and the same five-name component on that projection. -/
def Adj (c : Board) (u v : Pairs) : Prop :=
  ∃ h ∈ incidences c u, h ∈ incidences c v

def Vertex (c : Board) (u : Pairs) :=
  u ∈ candidates c.n (c.n-4) 256 ∧ extension c u ≠ 0

inductive Chain (c : Board) : Pairs → Pairs → Prop where
  | refl {u} : Vertex c u → Chain c u u
  | step {u v} : Vertex c u → Vertex c v → Adj c u v → Chain c u v
  | trans {u v w} : Chain c u v → Chain c v w → Chain c u w

theorem Chain.symm {c : Board} {u v : Pairs} (p : Chain c u v) : Chain c v u := by
  induction p with
  | refl h => exact .refl h
  | step v w h => obtain ⟨a,x,y⟩ := h; exact .step w v ⟨a,y,x⟩
  | trans _ _ l r => exact r.trans l

/-- A compact table address. Every entry is checked against the
actual sets of pairs. Injectivity of addresses is not needed. -/
def edgeNo (e : Nat) := (hi e - 1) * (hi e - 2) / 2 + (lo e - 1)
def address : Pairs → Nat
  | [e] => edgeNo e
  | [e,f] => let i := edgeNo e; i*(i-1)/2 + edgeNo f
  | [e,f,g] => let i := edgeNo e; let j := edgeNo f
               i*(i-1)*(i-2)/6 + j*(j-1)/2 + edgeNo g
  | _ => 0

def lookup (width : Nat) (data : Nat → Nat) (i : Nat) :=
  (data (i >>> 7) >>> (width * (i &&& 127))) &&& ((1 <<< width)-1)

structure Forest where
  c : Board
  roots : List Pairs
  table : Nat → Nat
  hubs : Nat → Nat

def Forest.code (g : Forest) (u : Pairs) := lookup 24 g.table (address u)
def Forest.col (g : Forest) (u : Pairs) := g.code u &&& 3
def Forest.depth (g : Forest) (u : Pairs) := (g.code u >>> 2) &&& 63
def Forest.hub (g : Forest) (h : Pairs × Nat) :=
  lookup 2 g.hubs (4*address h.1 + (h.2-1))
def insertEdge (e : Nat) : Pairs → Pairs
  | [] => [e]
  | f::es => if e > f then e :: f :: es else f :: insertEdge e es

def Forest.parent (g : Forest) (u : Pairs) :=
  let code := g.code u
  let a := (code >>> 8) &&& 255
  let b := code >>> 16
  insertEdge b (u.erase a)

def Forest.rep (g : Forest) (u : Pairs) := g.roots[g.col u - 1]?.getD []

def Forest.test (g : Forest) (u : Pairs) : Bool :=
  if extension g.c u = 0 then g.col u == 0 else
    g.col u != 0 && decide (g.col u ≤ g.roots.length) &&
    (incidences g.c u).all (fun h => g.hub h == g.col u) &&
    (if g.depth u = 0 then u == g.rep u else
      let v := g.parent u
      spelled g.c.n (g.c.n-4) 256 v && extension g.c v != 0 &&
      decide (g.depth v < g.depth u) &&
      (incidences g.c u).any fun h => (incidences g.c v).contains h)

def Forest.Certified (g : Forest) :=
  ∀ u ∈ candidates g.c.n (g.c.n-4) 256, g.test u = true

variable {g : Forest} {u v : Pairs}

theorem Forest.valid (h : g.Certified) (w : Vertex g.c u) :
    g.col u ≠ 0 ∧ g.col u ≤ g.roots.length ∧
    (∀ j ∈ incidences g.c u, g.hub j = g.col u) ∧
    (u = g.rep u ∨ ∃ v, Vertex g.c v ∧ g.depth v < g.depth u ∧ Adj g.c u v) := by
  have test := h u w.1
  simp only [Forest.test,ite_eq_right w.2,Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at test
  refine ⟨test.1.1.1,test.1.1.2,test.1.2,?_⟩
  have last := test.2
  split at last
  · exact Or.inl (beq_iff_eq.mp last)
  · simp only [Bool.and_eq_true, bne_iff_ne,decide_eq_true_eq,List.any_eq_true,
      List.contains_iff_mem] at last
    exact Or.inr ⟨g.parent u,⟨spelled_iff.mp last.1.1.1,last.1.1.2⟩,last.1.2,last.2⟩

theorem Forest.constant (h : g.Certified) (p : Chain g.c u v) : g.col u = g.col v := by
  induction p with
  | refl => rfl
  | step a b d =>
    obtain ⟨j,l,r⟩ := d
    exact ((valid h a).2.2.1 j l).symm.trans ((valid h b).2.2.1 j r)
  | trans _ _ a b => exact a.trans b

theorem Forest.connect (h : g.Certified) (w : Vertex g.c u) : Chain g.c u (g.rep u) := by
  generalize e : g.depth u = n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    rcases (valid h w).2.2.2 with base|⟨v,vw,d,adj⟩
    · exact base ▸ (Chain.refl w : Chain g.c u u) -- same representative
    · have step := Chain.step w vw adj
      have eq : g.rep u = g.rep v := by unfold rep; rw [constant h step]
      rw [eq]
      exact step.trans (ih _ (by rwa [←e]) vw rfl)

theorem Forest.components (h : g.Certified) (a : Vertex g.c u) (b : Vertex g.c v) :
    Chain g.c u v ↔ g.col u = g.col v := by
  refine ⟨constant h, fun eq => ?_⟩
  have r : g.rep u = g.rep v := by unfold rep; rw [eq]
  exact (connect h a).trans (r.symm ▸ (connect h b).symm)

end Qwe.PaperExchange
