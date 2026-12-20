import Qwe.PaperType41

/-! §§8.1 and 14.1. Transfer paths of the (4,1) diagram to signed
rows. The two projections of each marker share its ten fixed tags.
The class test supplies the paths through the common representative. -/
namespace Qwe.Rauzy.Near.Type41
open Qwe.PaperExchange
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

variable {x y i e f : Nat} {b : Bool} {bs : List Bool}

/-- Every outgoing edge really has the successor certified by the
point table. This follows from the previous proof of Finite check 23. -/
private theorem table :
    chart.state 0 = 0 ∧ chart.state chart.size = five4.state anchor ∧
    ∀ i ≤ chart.size, ∀ b, chart.next i b ≤ chart.size ∧
      PaperExchange.move five4.c (chart.state i) b = chart.state (chart.next i b) := by
  have tests := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp five4_verified.1).1).1
  have ok : five4.testOrbit anchor = true := List.all_eq_true.mp tests anchor (by decide +kernel)
  simp only [Five.testOrbit, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨_,zero⟩,root⟩,all⟩ := ok
  refine ⟨zero,root,?_⟩
  intro i hi b
  have u := List.all_eq_true.mp all i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [Orbit.testCell, Orbit.checkNext, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at u
  cases b
  · exact u.1.1
  · exact u.1.2

def OnChart (x : Nat) := ∃ i, i ≤ chart.size ∧ chart.state i = x ∧ x ≠ 0

theorem OnChart.next (mem : OnChart x) (mv : PaperExchange.move five4.c x b = y)
    (ok : y ≠ 0) : OnChart y := by
  obtain ⟨i,hi,rfl,_⟩ := mem
  obtain ⟨bound,move⟩ := table.2.2 i hi b
  exact ⟨_,bound,move.symm.trans mv,ok⟩

theorem OnChart.path (mem : OnChart x) (path : PaperExchange.Path five4.c x y) :
    OnChart y := by
  induction path with
  | refl => exact mem
  | cons b mv ok _ ih => exact ih (mem.next mv ok)

theorem OnChart.info (mem : OnChart x) :
    Valid (read x) ∧ ∀ b, follows x b = true := by
  obtain ⟨i,hi,rfl,ok⟩ := mem
  have pos := Nat.pos_of_ne_zero (fun e => ok (e ▸ table.1))
  have h := inspect_all i pos hi
  simp only [inspect, wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
  exact ⟨h.1.1.2,fun | false => h.1.2 | true => h.2⟩

/-- Transfer of all 480 move tests, including excluded moves. -/
theorem step_exact (mem : OnChart x) (b : Bool) :
    (Replay.step (read x) b = none ↔ PaperExchange.move five4.c x b = 0) ∧
    ∀ t, Replay.step (read x) b = some t →
      Equivalent t (read (PaperExchange.move five4.c x b)) := by
  have a := mem.info.2 b
  unfold follows at a
  cases m : Replay.step (read x) b with
  | none =>
    simp only [m, beq_iff_eq] at a
    exact ⟨iff_of_true rfl a,by intro t h; contradiction⟩
  | some u =>
    simp only [m, Bool.and_eq_true, bne_iff_ne] at a
    refine ⟨iff_of_false (by simp) a.1,?_⟩
    intro t h
    obtain rfl := Option.some.inj h
    exact agreesUpToNames_sound a.2

/-- A path on points with a prescribed word of winning rows lifts
to a path on the tagged rows with exactly that word. -/
theorem transfer (mem : OnChart x) (r : PaperExchange.replay five4.c x bs = y)
    (nonzero : y ≠ 0) :
    ∃ as t, Rauzy.Path (read x) as t ∧ as.map Prod.fst = bs ∧ Equivalent t (read y) := by
  induction bs generalizing x with
  | nil =>
    change x = y at r
    subst y
    exact ⟨[],_,.nil _,rfl,.refl _⟩
  | cons b bs ih =>
    simp only [PaperExchange.replay] at r
    split at r
    · exact (nonzero r.symm).elim
    next nz =>
      have next := mem.next rfl nz
      obtain ⟨as,z,p,w,eq⟩ := ih next r
      obtain ⟨good,correct⟩ := step_exact mem b
      cases m : Replay.step (read x) b with
      | none => exact (nz (good.mp m)).elim
      | some u =>
        obtain ⟨f,d,hf,sf,same⟩ := (correct u m).symm
        obtain ⟨cs,tr,wins⟩ := p.transport hf d
        rw [same] at tr
        have q : Equivalent z (rename f d z) := ⟨f,d,hf,sf,rfl⟩
        refine ⟨Shuffle.step (read x) b :: cs,_,.cons (Replay.legal m) tr,?_,q.symm.trans eq⟩
        exact congrArg (List.cons b) (wins.trans w)

/-- Recover the chosen two route words from the class certificate
for a five-name diagram. If the starting vertex can reach the target,
their certified representatives coincide. -/
theorem via_component {g : PaperExchange.Five} (h : g.cert = true)
    (v : g.Valid e) (w : g.Valid f) (p : g.Access e f) :
    ∃ r, g.state r ≠ 0 ∧
      PaperExchange.replay g.c (g.state e) (g.routes e).1 = g.state r ∧
      PaperExchange.replay g.c (g.state r) (g.routes f).2 = g.state f := by
  have tests := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1
  have member {i} (vi : g.Valid i) :
      ∃ r ∈ g.roots, g.label i = g.label r ∧
        PaperExchange.replay g.c (g.state i) (g.routes i).1 = g.state r ∧
        PaperExchange.replay g.c (g.state r) (g.routes i).2 = g.state i := by
    have t := List.all_eq_true.mp tests.2 i vi.1
    unfold PaperExchange.Five.testMember at t
    split at t
    · exact (vi.2 (beq_iff_eq.mp t)).elim
    obtain ⟨r,m,tr⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp t).2
    simp only [Bool.and_eq_true,beq_iff_eq] at tr
    exact ⟨r,m,tr.1.1,tr.1.2,tr.2⟩
  obtain ⟨r,hr,a,go,_⟩ := member v
  obtain ⟨t,ht,b,_,back⟩ := member w
  have eq := (PaperExchange.Five.component h v w).mp p
  have same : g.label r = g.label t := a.symm.trans (eq.trans b)
  have unique := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp h).2 r hr) t ht
  have rt : r = t := by simpa [same] using unique
  subst t
  have ok := List.all_eq_true.mp tests.1 r hr
  simp only [PaperExchange.Five.testOrbit,Bool.and_eq_true,bne_iff_ne] at ok
  exact ⟨r,ok.1.1.1.1.1,go,back⟩

private theorem here : five4.Valid anchor := by
  unfold PaperExchange.Five.Valid
  decide +kernel

theorem on_chart (v : five4.Valid e) : OnChart (five4.state e) :=
  OnChart.path ⟨_,Nat.le_refl _,table.2.1,here.2⟩ (type41_all here v)

private theorem cost (mem : OnChart x) (p : PaperExchange.replay five4.c x bs = y)
    (pos : y ≠ 0) : Cost bs.length (read x) (read y) := by
  obtain ⟨as,t,path,wins,eq⟩ := transfer mem p pos
  have len : as.length = bs.length := by rw [←wins,List.length_map]
  exact ⟨_,_,path,eq,len ▸ runs_le_length _⟩

def price (e f : Nat) := (five4.routes e).1.length + (five4.routes f).2.length

/-- The exchange in Finite check 23(1) now holds on the actual
tagged rows for every ordered pair of the fourteen choices. -/
theorem exchange (v : five4.Valid e) (w : five4.Valid f) :
    Cost (price e f) (read (five4.state e)) (read (five4.state f)) := by
  obtain ⟨r,live,go,back⟩ := via_component five4_verified.1 v w (type41_all v w)
  have mem := on_chart v
  have next := mem.path (PaperExchange.replay_sound go live)
  exact (cost mem go live).trans (cost next back w.2)

end Qwe.Rauzy.Near.Type41
