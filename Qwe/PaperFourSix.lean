import Qwe.PaperEntryCut
import Qwe.PaperChordDirection
import Qwe.NearOrder

/-! §8.4. Apply the bidirectional part of the six-name table.
In the exceptional component the only possible paths of an extra
letter are (7,4), (3,6) and (5,2) in top/bottom order. The other
components admit the reversible exchange to equal directions.
For a disconnected projection the split certificate rules out type (6). -/
namespace Qwe.Rauzy.PaperChord.Innermost
open Select Promote Marked Finite
open Qwe.PaperExchange.Entry PaperEntry
variable {s t : State} {i j a b k z : Nat}

def Side (s : State) (a b k : Nat) :=
  ((U s a < U s k ∧ V s k < V s a) ∨ (U s k < U s a ∧ V s a < V s k)) ∧
  ((U s a < U s b ∧ U s k < U s b ∧ V s a < V s b ∧ V s k < V s b) ∨
    (U s b < U s a ∧ U s b < U s k ∧ V s b < V s a ∧ V s b < V s k))

def Matched (s : State) (a k z : Nat) :=
  (((U s a < U s z ∧ U s z < U s k) ∨ (U s k < U s z ∧ U s z < U s a)) ↔
   ((V s a < V s z ∧ V s z < V s k) ∨ (V s k < V s z ∧ V s z < V s a)))

def Three (s : State) (i j k : Nat) :=
  ¬ Select.Neg s k ∧
  ((U s k < U s i ∧ V s j < V s k) ∨
    (U s i < U s k ∧ U s k < U s j ∧ V s i < V s k ∧ V s k < V s j) ∨
    (U s j < U s k ∧ V s k < V s i))

def AllThree (s : State) := ∀ i j, Shape s i j → ∀ k, Other s k → k ≠ i → k ≠ j → Three s i j k

private def three (s : State) :=
  let ns := Near.internalNames s
  ns.all fun i => ns.all fun j => !Check.shape s i j || ns.all fun k =>
    k == i || k == j || @decide (Three s i j k) (by unfold Three Select.Neg; infer_instance)

private theorem mem (m : Other s i) : i ∈ Near.internalNames s := by
  simpa [Near.internalNames,Other,Mem] using m

private theorem yes (p : Shape s i j) : Check.shape s i j = true := by
  simp only [Check.shape,Check.headsOK,Check.internal,Check.ordered,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨p.first,p.second⟩,p.minus,p.one⟩,p.minus',p.two⟩,p.up,p.down⟩

private theorem three_ok (h : three s = true) : AllThree s := by
  intro i j p k m a b
  have t := List.all_eq_true.mp (List.all_eq_true.mp h _ (mem p.one.1)) _ (mem p.two.1)
  simp only [yes p,Bool.not_true,Bool.false_or] at t
  simpa only [beq_iff_eq,Bool.or_eq_true,a,b,false_or,decide_eq_true_eq] using List.all_eq_true.mp t _ (mem m)

private def check (p : Local.Row) : Route → Bool
  | .blocked _ => true
  | .arm .. => false
  | .six u ds _ _ _ =>
    if G.col u == 1 then three (state p)
    else match Local.replay p (ds.flatMap Prod.fst) with
      | none => false
      | some q => Local.replay q (ds.reverse.flatMap Prod.snd) == some p

private def checks : List Local.Row → List Route → Bool
  | [],[] => true
  | p::ps,r::rs => check p r && checks ps rs
  | _,_ => false

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The literal rows have already been checked against the exhaustive
enumeration by PaperEntry.entryRows_eq. -/
private abbrev inputs := entryRows

private theorem merge {ps : List Local.Row} {rs : List Route} (n : Nat)
    (left : checks (ps.take n) (rs.take n) = true)
    (right : checks (ps.drop n) (rs.drop n) = true) : checks ps rs = true := by
  induction n generalizing ps rs with
  | zero => exact right
  | succ n ih =>
    cases ps <;> cases rs <;> simp only [List.take_succ_cons,List.take_nil,
      List.drop_succ_cons,List.drop_nil,checks,Bool.and_eq_true] at left right ⊢
    · contradiction
    · contradiction
    · exact ⟨left.1,ih left.2 right⟩

private theorem block0 : checks ((inputs.drop 0).take 12)
    ((sixRoutes.drop 0).take 12) = true := by decide +kernel
private theorem block12 : checks ((inputs.drop 12).take 12)
    ((sixRoutes.drop 12).take 12) = true := by decide +kernel
private theorem block24 : checks ((inputs.drop 24).take 12)
    ((sixRoutes.drop 24).take 12) = true := by decide +kernel
private theorem block36 : checks ((inputs.drop 36).take 12)
    ((sixRoutes.drop 36).take 12) = true := by decide +kernel
private theorem block48 : checks ((inputs.drop 48).take 12)
    ((sixRoutes.drop 48).take 12) = true := by decide +kernel
private theorem block60 : checks ((inputs.drop 60).take 12)
    ((sixRoutes.drop 60).take 12) = true := by decide +kernel
private theorem block72 : checks ((inputs.drop 72).take 12)
    ((sixRoutes.drop 72).take 12) = true := by decide +kernel
private theorem block84 : checks ((inputs.drop 84).take 12)
    ((sixRoutes.drop 84).take 12) = true := by decide +kernel
private theorem block96 : checks ((inputs.drop 96).take 12)
    ((sixRoutes.drop 96).take 12) = true := by decide +kernel
private theorem block108 : checks ((inputs.drop 108).take 12)
    ((sixRoutes.drop 108).take 12) = true := by decide +kernel
private theorem block120 : checks ((inputs.drop 120).take 12)
    ((sixRoutes.drop 120).take 12) = true := by decide +kernel
private theorem block132 : checks ((inputs.drop 132).take 12)
    ((sixRoutes.drop 132).take 12) = true := by decide +kernel
private theorem block144 : checks ((inputs.drop 144).take 12)
    ((sixRoutes.drop 144).take 12) = true := by decide +kernel
private theorem block156 : checks ((inputs.drop 156).take 12)
    ((sixRoutes.drop 156).take 12) = true := by decide +kernel
private theorem block168 : checks ((inputs.drop 168).take 12)
    ((sixRoutes.drop 168).take 12) = true := by decide +kernel

private theorem checked : checks Check.sixRows sixRoutes = true := by
  rw [entryRows_eq]
  refine merge 12 block0 ?_
  refine merge 12 block12 ?_
  refine merge 12 block24 ?_
  refine merge 12 block36 ?_
  refine merge 12 block48 ?_
  refine merge 12 block60 ?_
  refine merge 12 block72 ?_
  refine merge 12 block84 ?_
  refine merge 12 block96 ?_
  refine merge 12 block108 ?_
  refine merge 12 block120 ?_
  refine merge 12 block132 ?_
  refine merge 12 block144 ?_
  refine merge 12 block156 ?_
  refine merge 12 block168 ?_
  rfl

/-- On the numbered diagram, the return follows the reverse list of edges. Each
edge carries its own forward and return path of ordinary moves. -/
def Exchange (p : Local.Row) :=
  ∃ u v, PaperExchange.Chain G.c u v ∧
    PaperExchange.clear G.c v = true ∧ PaperExchange.twisted G.c v = true ∧
    ∃ q n m, Local.Path p n q ∧ Local.Path q m p ∧ Clear (state q) ∧ Twisted (state q)

private def Cases (p : Local.Row) :=
  PaperEntry.Split p ∨
    AllThree (state p) ∨ Exchange p

private theorem travel_word {ds : List Leg} {u v : PaperExchange.Pairs} {w : List Bool}
    (h : travel G u ds = some (v,w)) : ds.flatMap Prod.fst = w := by
  induction ds generalizing u v w with
  | nil => simp [travel] at h; exact h.2.symm
  | cons d ds ih =>
    simp only [travel] at h
    split at h
    · obtain ⟨⟨a,b⟩,eq,k⟩ := Option.map_eq_some_iff.mp h
      rw [List.flatMap_cons,ih eq]
      exact (Prod.mk.inj k).2
    · contradiction

private theorem plan_word {ds : List Leg} {u : PaperExchange.Pairs} {w : List Bool}
    (color : G.col u ≠ 1) (h : plan u ds = some w) : ds.flatMap Prod.fst = w := by
  change Option.bind (travel G u ds) (fun r => sixPlan u r.1 r.2) = some w at h
  cases e : travel G u ds with
  | none => rw [e] at h; contradiction
  | some r =>
    obtain ⟨v,a⟩ := r
    rw [e,Option.bind_some] at h
    simp only [sixPlan,beq_iff_eq,show PaperExchange.graph66.col u ≠ 1 from color,ite_false] at h
    split at h
    · exact (travel_word e).trans (Option.some.inj h)
    · contradiction

private theorem accept {p : Local.Row} {r : Route}
    (orig : test true p r = true) (h : check p r = true) (g : PaperEntry.guard p r = true) :
    Cases p := by
  cases r with
  | blocked marks => exact .inl ⟨marks,g⟩
  | arm => contradiction
  | six u ds i j e =>
    by_cases color : G.col u = 1
    · exact .inr (.inl (three_ok (by simpa [check,color] using h)))
    simp only [test,sixTest,Bool.and_eq_true,beq_iff_eq] at orig
    obtain ⟨_,⟨⟨⟨start,_⟩,_⟩,ok⟩⟩ := orig
    cases z : plan u ds with
    | none => simp [z] at ok
    | some w =>
      obtain ⟨v,chain,_,_,f⟩ := plan_sound start z
      obtain ⟨clear,twist⟩ := f.resolve_left (fun e => color e.1)
      cases l : Local.replay p w with
      | none => simp [z,l] at ok
      | some q =>
        simp only [z,l,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨_,cl⟩,sh⟩,ext⟩,agree⟩ := ok
        obtain ⟨other,ni,nj⟩ := Check.extra_ok ext
        have back : Local.replay q (ds.reverse.flatMap Prod.snd) = some p := by
          simpa [check,color,plan_word color z,l] using h
        exact .inr (.inr ⟨u,v,chain,clear,twist,q,_,_,Local.replay_path l,Local.replay_path back,
          Check.clear_ok cl,i,j,e,Check.shape_ok sh,other,ni,nj,agree⟩)

private theorem all_cases {ps : List Local.Row} {rs : List Route} (p : Local.Row)
    (orig : table true ps rs = true) (h : checks ps rs = true)
    (g : guards ps rs = true) (m : p ∈ ps) : Cases p := by
  induction ps generalizing rs with
  | nil => contradiction
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨o,tail⟩ := (Bool.and_eq_true _ _).mp orig
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp g
      rcases List.mem_cons.mp m with rfl|m
      · exact accept o a c
      · exact ih tail b d m

theorem classify (p : Local.Row) (m : p ∈ Check.sixRows) :
    PaperEntry.Split p ∨
      AllThree (state p) ∨ Exchange p :=
  all_cases p six_table checked guarded m

end Qwe.Rauzy.PaperChord.Innermost
