import Qwe.PaperSameDirection
import Qwe.PaperExchange66
import Qwe.PaperFiveLift
import Qwe.PromoteLift

/-! §§8.2 and 10.3. A bridge between the fixed-point diagrams of
Appendix A.2 and the normalized row checker. The six-name table uses
only exchanges in the certified forest, followed, in the component
of size 16, by the specified fourteen wins. -/
namespace Qwe.PaperExchange.Entry

def row (c : Board) (s : Nat) : Local.Row :=
  (normalized c s).map fun i => if i < 16 then Int.ofNat i else -Int.ofNat (i-16)

abbrev Leg := List Bool × List Bool

def trip (c : Board) (u v : Pairs) (d : Leg) :=
  let x := extension c u
  let y := extension c v
  x != 0 && y != 0 && replay c x d.1 == y && replay c y d.2 == x

theorem trip_sound {c : Board} {u v : Pairs} {d : Leg} (h : trip c u v d = true) :
    Path c (extension c u) (extension c v) ∧ Path c (extension c v) (extension c u) := by
  simp only [trip,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact ⟨replay_sound h.1.2 h.1.1.2,replay_sound h.2 h.1.1.1⟩

def vertex (g : Forest) (u : Pairs) :=
  spelled g.c.n (g.c.n-4) 256 u && extension g.c u != 0

theorem vertex_ok {g : Forest} {u : Pairs} : vertex g u = true ↔ Vertex g.c u := by
  simp only [vertex,Vertex,Bool.and_eq_true,spelled_iff,bne_iff_ne]

/-- At positive depth the certified parent is again a vertex. -/
theorem parent_vertex {g : Forest} {u : Pairs}
    (cert : g.Certified) (valid : Vertex g.c u) (pos : 0 < g.depth u) :
    Vertex g.c (g.parent u) := by
  have h := cert u valid.1
  simp only [Forest.test,ite_eq_right valid.2,ite_eq_right (Nat.ne_of_gt pos),
    Bool.and_eq_true,bne_iff_ne,spelled_iff] at h
  exact h.2.1.1

/-- Follow the same parent links as in the enumeration. For each
exchange decompose both actual winning words into successive lifts
of individual five-name wins, restoring the omitted matching each time. -/
def travel (g : Forest) (u : Pairs) : List Leg → Option (Pairs × List Bool)
  | [] => some (u,[])
  | d::ds =>
    let v := g.parent u
    if 0 < g.depth u ∧ FiveLift.test g.c u v d then
      (travel g v ds).map fun r => (r.1,d.1 ++ r.2)
    else none

theorem travel_sound {g : Forest} {u v : Pairs} {ds : List Leg} {w : List Bool}
    (cert : g.Certified) (valid : Vertex g.c u) (h : travel g u ds = some (v,w)) :
    Chain g.c u v ∧ Path g.c (extension g.c u) (extension g.c v) ∧
      Path g.c (extension g.c v) (extension g.c u) := by
  induction ds generalizing u w with
  | nil =>
    simp [travel] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.refl valid,.refl _,.refl _⟩
  | cons d ds ih =>
    simp only [travel] at h
    split at h
    · rename_i checks
      have vt := parent_vertex cert valid checks.1
      obtain ⟨out,back,adj⟩ := FiveLift.sound checks.2
      cases k : travel g (g.parent u) ds with
      | none => simp [k] at h
      | some r =>
        obtain ⟨x,word⟩ := r
        simp [k] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨edge,go,ret⟩ := ih vt k
        exact ⟨.trans (.step valid vt adj) edge,
          (replay_sound out vt.2).trans go,ret.trans (replay_sound back valid.2)⟩
    · contradiction

def sixPlan (u v : Pairs) (w : List Bool) :=
  let g := graph66
  if g.col u == 1 then
    if v == [edge 2 7, edge 1 6] then some (w ++ entryMoves) else none
  else if clear g.c v && twisted g.c v then some w else none

def plan (u : Pairs) (ds : List Leg) :=
  (travel graph66 u ds).bind fun r => sixPlan u r.1 r.2

theorem plan_sound {u : Pairs} {ds : List Leg} {w : List Bool}
    (start : vertex graph66 u = true) (h : plan u ds = some w) :
    ∃ v, Chain graph66.c u v ∧
      Path graph66.c (extension graph66.c u) (extension graph66.c v) ∧
      Path graph66.c (extension graph66.c v) (extension graph66.c u) ∧
      ((graph66.col u = 1 ∧ v = [edge 2 7, edge 1 6] ∧ ∃ a, w = a ++ entryMoves) ∨
        (clear graph66.c v = true ∧ twisted graph66.c v = true)) := by
  unfold plan at h
  cases k : travel graph66 u ds with
  | none => simp [k] at h
  | some r =>
    obtain ⟨v,a⟩ := r
    obtain ⟨chain,go,back⟩ := travel_sound graph66_check.1 (vertex_ok.mp start) k
    refine ⟨v,chain,go,back,?_⟩
    simp only [k,Option.bind_some,sixPlan] at h
    split at h
    · rename_i col
      split at h
      · rename_i eq
        exact .inl ⟨beq_iff_eq.mp col,beq_iff_eq.mp eq,a,(Option.some.inj h).symm⟩
      · contradiction
    split at h
    · exact .inr (Bool.and_eq_true _ _ |>.mp (by assumption))
    contradiction

end Qwe.PaperExchange.Entry

namespace Qwe.Rauzy.PaperEntry
open Promote Promote.Check Select Finite
open Qwe.PaperExchange.Entry
abbrev G := Qwe.PaperExchange.graph66

/-- Each small diagram has a vertex of the five-name graph. -/
inductive Route where
  | blocked (support : List Nat)
  | arm (k e f : Nat) (d : Leg) (i j : Nat)
  | six (u : List Nat) (ds : List Leg) (i j e : Nat)

def armTest (p : Local.Row) (k e f : Nat) (d : Leg) (i j : Nat) :=
  let c := PaperExchange.board 5 k
  row c (PaperExchange.extension c [e]) == p &&
    trip c [e] [f] d && PaperExchange.clear c [f] &&
    match Local.replay p d.1 with
    | none => false
    | some q => decide (d.1.length ≤ 10) && clear (state q) && shape (state q) i j

def sixTest (p : Local.Row) (u : List Nat) (ds : List Leg) (i j e : Nat) :=
  vertex G u && row G.c (PaperExchange.extension G.c u) == p && PaperExchange.clear G.c u &&
    match plan u ds with
    | none => false
    | some w =>
      match Local.replay p w with
      | none => false
      | some q =>
        let s := state q
        decide (w.length ≤ 70) && clear s && shape s i j && extra s i j e &&
          decide (PaperChord.Same s i j e)

def test (six : Bool) (p : Local.Row) : Route → Bool
  -- The nonconstant colouring of every blocked row is checked in PaperEntryCut.
  | .blocked _ => six
  | .arm k e f d i j => !six && armTest p k e f d i j
  | .six u ds i j e => six && sixTest p u ds i j e

def table (six : Bool) : List Local.Row → List Route → Bool
  | [],[] => true
  | p::ps,h::hs => test six p h && table six ps hs
  | _,_ => false

def Reached (p : Local.Row) : Prop :=
  ∃ d q, Local.Path p d q ∧ d ≤ 10 ∧ Clear (state q) ∧ Base (state q)

/-- Retain the geometric evidence in addition to replaying on rows. -/
def OnDiagram (six : Bool) (p : Local.Row) : Prop :=
  if six then
    ∃ u v, row G.c (PaperExchange.extension G.c u) = p ∧ PaperExchange.Chain G.c u v ∧
      PaperExchange.Path G.c (PaperExchange.extension G.c u) (PaperExchange.extension G.c v) ∧
      PaperExchange.Path G.c (PaperExchange.extension G.c v) (PaperExchange.extension G.c u) ∧
      ((G.col u = 1 ∧ v = [PaperExchange.edge 2 7, PaperExchange.edge 1 6]) ∨
        (PaperExchange.clear G.c v = true ∧ PaperExchange.twisted G.c v = true))
  else
    ∃ c e f, row c (PaperExchange.extension c [e]) = p ∧
      PaperExchange.Path c (PaperExchange.extension c [e]) (PaperExchange.extension c [f]) ∧
      PaperExchange.Path c (PaperExchange.extension c [f]) (PaperExchange.extension c [e]) ∧
      PaperExchange.clear c [f] = true

/-- The five-name check has no excluded vertices. Six-name vertices
also require the separate component check (PaperEntry.on_cycle). -/
theorem sound {p : Local.Row} {h : Route} (ok : test false p h = true) :
    OnDiagram false p ∧ Reached p := by
  cases h with
  | blocked => contradiction
  | six => contradiction
  | arm k e f d i j =>
    simp only [test,armTest,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨_,⟨⟨⟨eq,tr⟩,c⟩,a⟩⟩ := ok
    obtain ⟨x,y⟩ := trip_sound tr
    refine ⟨⟨_,_,_,eq,x,y,c⟩,?_⟩
    cases l : Local.replay p d.1 with
    | none => simp [l] at a
    | some q =>
      simp only [l,Bool.and_eq_true,decide_eq_true_eq] at a
      exact ⟨_,_,Local.replay_path l,a.1.1,clear_ok a.1.2,i,j,shape_ok a.2⟩

theorem all_checked {ps : List Local.Row} {hs : List Route}
    (ok : table false ps hs = true) (p : Local.Row) (mem : p ∈ ps) :
    OnDiagram false p ∧ Reached p := by
  induction ps generalizing hs with
  | nil => contradiction
  | cons a ps ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
      rcases List.mem_cons.mp mem with rfl|m
      · exact sound head
      exact ih tail m

end Qwe.Rauzy.PaperEntry
