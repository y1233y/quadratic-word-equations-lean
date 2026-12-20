import Qwe.PaperExchangeCount

/-! Common lifts on the sixteen original points of Appendix A.2.
A vertex is encoded as 2 e + i, for an admissible pair e and a
parity i. Every edge below is obtained by matching numbered lifts. -/
namespace Qwe.PaperExchange.Overlap

/-- The two columns of five triples in the appendix. -/
def anchors (p : Nat) : List Pairs :=
  if p = 0 then
    [[edge 6 12,edge 2 5,edge 1 3],
     [edge 5 11,edge 2 8,edge 1 3],
     [edge 10 12,edge 2 7,edge 1 4],
     [edge 6 13,edge 2 12,edge 1 5],
     [edge 4 10,edge 3 13,edge 1 9]]
  else
    [[edge 7 13,edge 2 5,edge 1 3],
     [edge 8 13,edge 6 11,edge 1 3],
     [edge 4 13,edge 3 8,edge 1 5],
     [edge 10 12,edge 3 9,edge 1 6],
     [edge 8 12,edge 3 13,edge 1 11]]

def canon (u : Pairs) := u.foldr insertEdge []

def admissible (c : Board) (e : Nat) := e != edge 1 (lo c.b) && one c [e]
def options (c : Board) := (edges 8).filter (admissible c)
def nodes (c : Board) := (options c).flatMap fun e => [2*e,2*e+1]

def numbering (c : Board) (e : Nat) : List Nat :=
  match contract c [e] with
  | none => []
  | some d => root d

def globalEdge (o e : Nat) := edge (atPt o (lo e)) (atPt o (hi e))
def liftMatching (o l : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => pair (atPt o i) (atPt o (atPt l i)) ||| liftMatching o l i

def lift (o e s : Nat) :=
  16*(pair (lo e) (hi e) ||| liftMatching o (hi s) 14) + atPt o (lo s)

structure Table where
  top : Forest
  k : Nat
  /-- For each original pair, which parity is on side 0? -/
  flip : Nat
  /-- Indexed by vertex. Rows store successor bits and tree data. -/
  data : Nat → Nat

def Table.c (g : Table) := board 8 g.k
def Table.nodeList (g : Table) := nodes g.c
def Table.color (g : Table) (x : Nat) := (x%2) ^^^ ((g.flip >>> (x/2)) &&& 1)

def Table.eligible (g : Table) (t : Pairs) :=
  spelled 7 3 256 t && extension g.top.c t != 0

/-- The choice of f is skipped precisely when it is inadmissible
or the remaining triple is absent from the seven-name list. -/
def Table.reverseLift (g : Table) (w : Pairs) (s f : Nat) : Bool × List Nat :=
  if !admissible g.c f then (true,[]) else
  let p := numbering g.c f
  let t := canon ((w.erase f).map (localEdge p))
  if !g.eligible t then (true,[]) else
  let l := g.top.col t
  (lift (pack p) f (extension g.top.c t) == s && (l == 1 || l == 2),[2*f+(l-1)])

def combine (a b : Bool × List Nat) := (a.1 && b.1, a.2 ++ b.2)

def Table.triple (g : Table) (u : Nat) (a : Pairs) : Bool × List Nat :=
  let e := u / 2
  let o := pack (numbering g.c e)
  let t := canon a
  let moved := t.map (globalEdge o)
  let w := e :: moved
  let s := extension g.c w
  let ok := g.eligible t && g.top.col t == u%2 + 1 && s != 0 &&
    lift o e (extension g.top.c t) == s
  (moved.map (g.reverseLift w s)).foldr combine (ok,[])

def Table.out (g : Table) (u : Nat) :=
  ((anchors (u%2)).map (g.triple u)).foldr combine (true,[])

def mask : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| mask xs

theorem mask_spec {x : Nat} {xs : List Nat} :
    (mask xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons a l ih => rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

def Table.bits (g : Table) (u : Nat) := g.data u >>> 16
def Table.prev (g : Table) (u : Nat) := g.data u &&& 511
def Table.d (g : Table) (u : Nat) := (g.data u >>> 9) &&& 127
def Table.adj (g : Table) (u v : Nat) :=
  (g.bits u).testBit v || (g.bits v).testBit u
def Table.root (g : Table) (u : Nat) :=
  let e := (options g.c).headD 0
  2*e + (g.color u ^^^ g.color (2*e))

def Table.test (g : Table) (u : Nat) : Bool :=
  let links := g.out u
  links.1 && mask links.2 == g.bits u &&
  (links.2.all fun v => g.color u == g.color v && g.nodeList.contains v) &&
  (if g.d u = 0 then u == g.root u else
    let v := g.prev u
    g.nodeList.contains v && g.adj u v && decide (g.d v < g.d u))

def Table.Certified (g : Table) := ∀ u ∈ g.nodeList, g.test u = true

/-- Count every distinct undirected overlap once even if several
different triples realize it, or both orientations were found. -/
def Table.size (g : Table) :=
  (g.nodeList.map fun u =>
    (g.nodeList.filter fun v => decide (u < v) && g.adj u v).length).sum

def Common (g : Table) (u v : Nat) := v ∈ (g.out u).2 ∨ u ∈ (g.out v).2
inductive Chain (g : Table) : Nat → Nat → Prop where
  | refl {u} : u ∈ g.nodeList → Chain g u u
  | step {u v} : u ∈ g.nodeList → v ∈ g.nodeList → Common g u v → Chain g u v
  | trans {u v w} : Chain g u v → Chain g v w → Chain g u w

variable {g : Table} {u v : Nat}

theorem Chain.symm (p : Chain g u v) : Chain g v u := by
  induction p with
  | refl a => exact .refl a
  | step a b e => exact .step b a (Or.symm e)
  | trans _ _ a b => exact .trans b a

theorem Table.correct (h : g.Certified) (x : u ∈ g.nodeList) :
    (g.out u).1 = true ∧ mask (g.out u).2 = g.bits u ∧
    (∀ v ∈ (g.out u).2, g.color u = g.color v ∧ v ∈ g.nodeList) ∧
    (u = g.root u ∨ ∃ v ∈ g.nodeList, g.adj u v = true ∧ g.d v < g.d u) := by
  have y := h u x
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at y
  refine ⟨y.1.1.1,y.1.1.2,y.1.2,?_⟩
  have r := y.2
  split at r
  · exact Or.inl (beq_iff_eq.mp r)
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at r
    exact Or.inr ⟨g.prev u,r.1.1,r.1.2,r.2⟩

theorem Table.adj_iff (h : g.Certified) (x : u ∈ g.nodeList) (y : v ∈ g.nodeList) :
    g.adj u v = true ↔ Common g u v := by
  rw [adj,←(correct h x).2.1,←(correct h y).2.1,Bool.or_eq_true,mask_spec,mask_spec]
  rfl

theorem Table.constant (h : g.Certified) (p : Chain g u v) : g.color u = g.color v := by
  induction p with
  | refl => rfl
  | step a b w =>
    rcases w with w|w
    · exact ((correct h a).2.2.1 _ w).1
    · exact ((correct h b).2.2.1 _ w).1.symm
  | trans _ _ a b => exact a.trans b

theorem Table.to_root (h : g.Certified) (x : u ∈ g.nodeList) : Chain g u (g.root u) := by
  generalize e : g.d u = n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    rcases (correct h x).2.2.2 with a | ⟨v,y,b,d⟩
    · exact a ▸ (Chain.refl x : Chain g u u)
    · have p := Chain.step x y ((adj_iff h x y).mp b)
      have eq : g.root u = g.root v := by unfold root; rw [constant h p]
      rw [eq]
      exact p.trans (ih _ (by rwa [←e]) y rfl)

theorem Table.components (h : g.Certified) (x : u ∈ g.nodeList) (y : v ∈ g.nodeList) :
    Chain g u v ↔ g.color u = g.color v := by
  refine ⟨constant h,fun eq => ?_⟩
  have r : g.root u = g.root v := by unfold root; rw [eq]
  exact (to_root h x).trans (r.symm ▸ (to_root h y).symm)

def Table.covers (g : Table) :=
  g.nodeList.all fun x => (options g.c).all fun e =>
    (g.color x == g.color (2*e)) != (g.color x == g.color (2*e+1))

/-- From either class over the first pair we can reach exactly one
of the two classes over each prescribed admissible pair. -/
theorem Table.prescribe (h : g.Certified) (cov : g.covers = true)
    (x : u ∈ g.nodeList) {e} (he : e ∈ options g.c) :
    (Chain g u (2*e) ∧ ¬Chain g u (2*e+1)) ∨
    (Chain g u (2*e+1) ∧ ¬Chain g u (2*e)) := by
  have a : 2*e ∈ g.nodeList := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have b : 2*e+1 ∈ g.nodeList := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have p := List.all_eq_true.mp (List.all_eq_true.mp cov _ x) _ he
  rw [components h x a,components h x b]
  by_cases z : g.color u = g.color (2*e)
  · simp [z] at p
    exact Or.inl ⟨z,by rwa [z]⟩
  · have e1 : (g.color u == g.color (2*e)) = false := by simpa using z
    rw [e1] at p
    exact Or.inr ⟨by simpa using p,z⟩

end Qwe.PaperExchange.Overlap
