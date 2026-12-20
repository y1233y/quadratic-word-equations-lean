import Qwe.PositivePath

/-!
# Positive winners, Lemmas 22 and 17(2)

The endpoints here agree literally as signed rows with arbitrary directed
gap contents. No renaming or choice of reference signs is required.
The argument does not need irreducibility of either full endpoint.
-/
namespace Qwe.Rauzy
open Plus

variable {s t : State} {as : List Act} {C : Nat}

private theorem palette_all (v : Valid s) (all : AllPos s) :
    Palette (fun _ => true) s.1 s.2 := by
  intro x hx y hy eq
  have same := (palette v x hx y hy eq).mpr
  exact iff_of_true (same (beq_iff_eq.mpr (all _ (List.mem_map_of_mem hx)))) rfl

private theorem unbarred {u v q : Row}
    (p : Palette (fun _ => true) u v) (w : Win u v q) : Spin u v q := by
  cases w with
  | pos d => exact .take d rfl rfl
  | @neg x y g t a c diff =>
    have bad : x.sign = !x.sign := (p x (List.mem_cons_self ..)
      ⟨x.name,!x.sign,g⟩ (by simp) rfl).mpr rfl
    exact False.elim ((show ∀ b : Bool, b ≠ !b by decide) x.sign bad)

private theorem full_trace (p : Path s as t) (all : Palette (fun _ => true) s.1 s.2) :
    Trace s.1 s.2 (as.map Prod.fst) t.1 t.2 := by
  induction p with
  | nil => exact .nil _ _
  | @cons s t q a as h p ih =>
    rcases a with ⟨b,e⟩
    have turn : Turn s b t := h.1
    cases turn with
    | top w _ =>
      have r := unbarred all w
      exact .top r (ih (all.perm .rfl r.perm))
    | bottom w _ =>
      have r := unbarred all.swap w
      exact .bottom r (ih (all.perm r.perm .rfl))

private theorem ready_all (d : Distinct s) :
    Ready (fun _ => true) s.1 ∧ Ready (fun _ => true) s.2 := by
  obtain ⟨i,j,u,v,e,f,_⟩ := d
  change names s.1 = i::u at e
  change names s.2 = j::v at f
  constructor
  · cases h : s.1 with
    | nil => rw [h] at e; cases e
    | cons => exact ⟨_,_,rfl,rfl⟩
  · cases h : s.2 with
    | nil => rw [h] at f; cases f
    | cons => exact ⟨_,_,rfl,rfl⟩

/-- Lemma 22. In an all-positive pair, the given path need not have
a separate hypothesis about the types of its moves. -/
theorem positive_exact (dm : DayManea C) (v : Valid s) (d : Distinct s)
    (all : AllPos s) (p : Path s as t) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ C * (2 * s.1.length)^10 := by
  have pal := palette_all v all
  have r := full_trace p pal
  obtain ⟨i,j⟩ := ready_all d
  obtain ⟨l,m⟩ := ready_all (p.distinct d)
  exact checkpoint dm r v pal i j l m

theorem positive_cost (dm : DayManea C) (v : Valid s) (d : Distinct s)
    (all : AllPos s) (p : Path s as t) : Cost (C * (2 * s.1.length)^10) s t :=
  ExactCost.cost (positive_exact dm v d all p)

/-- Lemma 17(2). The extra two runs pay for possible incomplete blocks
at the start and the end. Negative losers are permitted. -/
theorem onlyS_exact (dm : DayManea C) (v : Valid s) (p : Path s as t) (o : OnlyS as) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ C * (2 * s.1.length)^10 + 2 :=
  Plus.shorten dm (trace_of_path p v o) v

theorem onlyS_cost (dm : DayManea C) (v : Valid s) (d : Distinct s)
    (_it : Irred t) (p : Path s as t) (o : OnlyS as) :
    Cost ((C * 2^10 + 2) * s.1.length^10) s t := by
  have path : ExactCost (C * (2 * s.1.length)^10 + 2) s t := onlyS_exact dm v p o
  obtain ⟨x,u,e,_⟩ := (ready_all d).1
  have pos : 0 < s.1.length := by rw [e]; simp
  have pow := Nat.pow_pos (n := 10) pos
  apply path.cost.mono
  rw [Nat.mul_pow, Nat.add_mul, ← Nat.mul_assoc]
  omega

end Qwe.Rauzy
