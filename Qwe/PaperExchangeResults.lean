import Qwe.PaperExchange62
import Qwe.PaperExchange63
import Qwe.PaperExchange64
import Qwe.PaperExchange65
import Qwe.PaperExchange66
import Qwe.PaperExchange77

/-! Conclusions of Finite check 23 on five, six and seven names.
All point and projection tests are over the numbered representation
of Appendix A.1. The undirected edges used on the larger diagrams
carry two directed paths on the corresponding five-name diagram. -/
namespace Qwe.PaperExchange
set_option exponentiation.threshold 2048

def small := [five2,five3,five4,five5]

def Five.support (g : Five) :=
  decide (g.labels < 2^1024) &&
  (List.range 256).all fun e =>
    g.label e == 0 || ((edges 5).contains e && g.state e != 0)

theorem supports : small.all Five.support = true := by decide +kernel

theorem verified {g : Five} (h : g ∈ small) : g.cert = true := by
  simp [small] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact five2_verified.1
  · exact five3_verified.1
  · exact five4_verified.1
  · exact five5_verified.1

theorem supported {g : Five} (h : g ∈ small) {e : Nat} (v : g.label e ≠ 0) :
    g.Valid e := by
  obtain ⟨bd,test⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp supports g h)
  by_cases size : e < 256
  · have t := List.all_eq_true.mp test e (List.mem_range.mpr size)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,bne_iff_ne] at t
    exact t.resolve_left v
  · have lim := Nat.lt_of_lt_of_le (of_decide_eq_true bd)
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 1024 ≤ 4*e by omega))
    apply False.elim
    apply v
    rw [Five.label,atPt,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lim]
    rfl

theorem five_clear {g : Five} (h : g ∈ small) {e : Nat} (v : g.Valid e) :
    ∃ r, g.Valid r ∧ clear g.c [r] = true ∧ g.Access e r ∧ g.Access r e := by
  obtain ⟨r,hr,_,a,b,cl⟩ := Five.trip (verified h) v
  have ok := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp (verified h)).1).1 r hr
  simp only [Five.testOrbit,Bool.and_eq_true,bne_iff_ne] at ok
  exact ⟨r,supported h ok.1.1.1.2,cl,a,b⟩

theorem type41_all {e f : Nat} (v : five4.Valid e) (w : five4.Valid f) :
    five4.Access e f := by
  have check : ((edges 5).all fun e => five4.state e == 0 || five4.label e == 1) = true := by
    decide +kernel
  have label {d} (x : five4.Valid d) : five4.label d = 1 := by
    have ok := List.all_eq_true.mp check d x.1
    rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at ok
    exact ok.resolve_left x.2
  exact (Five.component five4_verified.1 v w).mpr ((label v).trans (label w).symm)

private theorem pick {k a : Nat} (h : fiveClass k a ≠ 0) :
    ∃ g ∈ small, k = g.k ∧ ∀ d, fiveClass k d = g.label d := by
  unfold fiveClass at h
  split at h
  · subst k; exact ⟨five2,by simp [small],rfl,fun _ => rfl⟩
  split at h
  · subst k; exact ⟨five3,by simp [small],rfl,fun _ => rfl⟩
  split at h
  · subst k; exact ⟨five4,by simp [small],rfl,fun _ => rfl⟩
  split at h
  · subst k; exact ⟨five5,by simp [small],rfl,fun _ => rfl⟩
  exact False.elim (h rfl)

theorem corresponding_paths {c : Board} {u v : Pairs} (a : Adj c u v) :
    ∃ e ∈ u, ∃ f ∈ v, u.erase e = v.erase f ∧
      let view := fiveView c (u.erase e)
      ∃ g ∈ small, view.1 = g.k ∧
        g.Access (localEdge view.2 e) (localEdge view.2 f) ∧
        g.Access (localEdge view.2 f) (localEdge view.2 e) := by
  obtain ⟨j,h,k⟩ := a
  obtain ⟨p,q⟩ := List.mem_filter.mp h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
  obtain ⟨f,hf,r⟩ := List.mem_map.mp (List.mem_filter.mp k).1
  have same : u.erase e = v.erase f := (congrArg Prod.fst r).symm
  refine ⟨e,he,f,hf,same,?_⟩
  replace r := congrArg Prod.snd r
  simp only [incidence,←same,bne_iff_ne] at q r
  obtain ⟨g,member,z,both⟩ := pick q
  rw [both] at q
  rw [both,both] at r
  have x := supported member q
  have y := supported member (r ▸ q : g.label (localEdge (fiveView c (u.erase e)).2 f) ≠ 0)
  exact ⟨g,member,z,(Five.component (verified member) x y).mpr r.symm,
    (Five.component (verified member) y x).mpr r⟩

/-- Reach the state on the left of the fourteen moves, or reach an
empty-tail, same-direction lift by reversible exchanges alone. -/
def exceptional := [edge 2 7,edge 1 6]
def finish := [edge 8 10,edge 2 4]

def ready (c : Board) (v : Pairs) := clear c v && twisted c v

def rootTest (g : Forest) :=
  g.roots.all fun v => ready g.c v || (lo g.c.b == 11 && v == exceptional)

def six := [graph62,graph63,graph64,graph65,graph66]

theorem six_roots : six.all rootTest = true := by decide +kernel

theorem six_checks {g} (hg : g ∈ six) :
    g.Certified ∧ ∀ u, Vertex g.c u → extra g u = true := by
  simp [six] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact graph62_check
  · exact graph63_check
  · exact graph64_check
  · exact graph65_check
  · exact graph66_check

theorem six_alternative {g : Forest} (hg : g ∈ six) {u : Pairs} (v : Vertex g.c u) :
    (∃ w, Chain g.c u w ∧ ready g.c w = true) ∨
    (Chain g.c u exceptional ∧ twisted g.c u = false ∧
      (clear g.c u = true → diffThree g.c u = true)) := by
  obtain ⟨cert,extraU⟩ := six_checks hg
  have le := (Forest.valid cert v).2.1
  have nz := (Forest.valid cert v).1
  have m : g.rep u ∈ g.roots := by
    have b : g.col u - 1 < g.roots.length := by omega
    rw [Forest.rep,List.getElem?_eq_getElem b]
    exact List.getElem_mem _
  have t := List.all_eq_true.mp (List.all_eq_true.mp six_roots g hg) _ m
  have path := Forest.connect cert v
  rcases Bool.or_eq_true _ _ |>.mp t with y|y
  · exact Or.inl ⟨_,path,y⟩
  obtain ⟨size,rep⟩ := Bool.and_eq_true _ _ |>.mp y
  have num : g.c.n = 6 ∧ g.col u = 1 := by
    have good : six.all (fun f => f.c.n == 6 && (lo f.c.b != 11 ||
        f.roots == [exceptional,[131,66],[99,66]])) = true := by decide +kernel
    have z := List.all_eq_true.mp good _ hg
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at z
    have roots := z.2.resolve_left (fun ne => ne (beq_iff_eq.mp size))
    rw [Forest.rep,roots] at rep
    rw [roots] at le
    change g.col u ≤ 3 at le
    have cases : g.col u = 1 ∨ g.col u = 2 ∨ g.col u = 3 := by omega
    refine ⟨z.1,?_⟩
    rcases cases with a|a|a
    · exact a
    · rw [a] at rep; contradiction
    · rw [a] at rep; contradiction
  have ext := extraU _ v
  simp only [extra,num.1,num.2,beq_iff_eq.mp size] at ext
  refine Or.inr ⟨(beq_iff_eq.mp rep) ▸ path,?_⟩
  cases z : clear g.c u <;> simpa [z] using ext

theorem fourteen_step_bridge : Path graph66.c
    (extension graph66.c exceptional) (extension graph66.c finish) ∧
    ready graph66.c finish = true := by
  refine ⟨replay_sound (bs := entryMoves) ?_ ?_,?_⟩ <;> decide +kernel

def anchor0 := [edge 8 12,edge 9 11,edge 1 3]
def anchor1 := [edge 10 12,edge 4 6,edge 1 3]

theorem seven_parity {u v : Pairs} (a : Vertex graph77.c u) (b : Vertex graph77.c v) :
    Chain graph77.c u v ↔
      parity graph77.c (extension graph77.c u) = parity graph77.c (extension graph77.c v) := by
  have col {t} (h : Vertex graph77.c t) :
      graph77.col t = 1 + parity graph77.c (extension graph77.c t) := by
    exact beq_iff_eq.mp (show (graph77.col t == 1 + parity graph77.c (extension graph77.c t)) = true from
      graph77_check.2 t h)
  rw [Forest.components graph77_check.1 a b,col a,col b,Nat.add_left_cancel_iff]

theorem seven_target {u : Pairs} (a : Vertex graph77.c u) :
    ∃ v, Chain graph77.c u v ∧ target graph77.c v = true := by
  have sample :
      (spelled 7 3 256 anchor0 = true ∧ extension graph77.c anchor0 ≠ 0 ∧
        graph77.col anchor0 = 1 ∧ target graph77.c anchor0 = true) ∧
      (spelled 7 3 256 anchor1 = true ∧ extension graph77.c anchor1 ≠ 0 ∧
        graph77.col anchor1 = 2 ∧ target graph77.c anchor1 = true) := by decide +kernel
  obtain ⟨⟨s,x,p,t⟩,⟨r,z,q,w⟩⟩ := sample
  have b : Vertex graph77.c anchor0 := ⟨spelled_iff.mp s,x⟩
  have c : Vertex graph77.c anchor1 := ⟨spelled_iff.mp r,z⟩
  obtain ⟨nz,le,_⟩ := Forest.valid graph77_check.1 a
  change graph77.col u ≤ 2 at le
  by_cases y : graph77.col u = 1
  · exact ⟨_,(Forest.components graph77_check.1 a b).mpr (y.trans p.symm),t⟩
  · exact ⟨_,(Forest.components graph77_check.1 a c).mpr (by omega),w⟩

end Qwe.PaperExchange
