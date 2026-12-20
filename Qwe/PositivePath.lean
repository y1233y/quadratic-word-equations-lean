import Qwe.PositiveBlocks
import Qwe.RauzyCore

/-! Positive rotations read in the full directed ordinary-move graph. -/
namespace Qwe.Rauzy.Plus

variable {u v t w z : Row} {s q : State} {a : Act} {as : List Act}
    {ds : List Bool} {act : Nat → Bool}

theorem Spin.win (s : Spin u v t) : Win u v t := by
  cases s with
  | @take x y e w a c diff same sign =>
    rcases e with ⟨i,d,g⟩
    change i = x.name at same
    change d = x.sign at sign
    subst i d
    exact .pos diff

theorem Spin.distinct (s : Spin u v t) (nd : (names v).Nodup) : Distinct (u,t) := by
  cases s with
  | @take x y e w a c diff same sign =>
    cases a with
    | nil => exact ⟨_,_,_,_,rfl,rfl,diff⟩
    | cons h a =>
      refine ⟨_,_,_,_,rfl,rfl,?_⟩
      intro eq
      have hnd := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      exact hnd (List.mem_map.mpr ⟨e,by simp,same.trans eq⟩)

theorem SwapDistinct (h : Distinct (u,v)) : Distinct (v,u) := by
  obtain ⟨i,j,a,b,e,f,d⟩ := h
  exact ⟨j,i,b,a,f,e,d.symm⟩

private theorem winning {x y : Cell} {u v : Row} :
    (event (x::u,y::v) false).negWin = false ↔
      signAt (x::u) x.name = signAt (y::v) x.name := by
  simp [event,Negative.event,names]

theorem Spin.flag (s : Spin u v t) (nd : (names v).Nodup) :
    (event (u,v) false).negWin = false := by
  cases s with
  | @take x y e w a c diff same sign =>
    have h := signAt_mem (x := e) nd (by simp)
    rw [same,sign] at h
    rw [winning,signAt_cons,ite_eq_left rfl,h]

theorem of_win (s : Win u v t) (nd : (names v).Nodup)
    (pos : (event (u,v) false).negWin = false) : Spin u v t := by
  cases s with
  | pos diff => exact .take diff rfl rfl
  | @neg x y g w a c diff =>
    have h := signAt_mem (x := ⟨x.name,!x.sign,g⟩) nd (by simp)
    have ne := winning.mp pos
    rw [signAt_cons,ite_eq_left rfl] at ne
    have bad : x.sign = !x.sign := ne.trans h
    exact False.elim ((show ∀ b : Bool, b ≠ !b by decide) x.sign bad)

theorem trace_of_path (p : Path s as q) (v : Valid s) (only : OnlyS as) :
    Trace s.1 s.2 (as.map Prod.fst) q.1 q.2 := by
  induction p with
  | nil => exact .nil _ _
  | @cons s t q a as h p ih =>
    have flag := only a (List.mem_cons_self ..)
    have tail := ih (h.valid v) (fun i m => only i (List.mem_cons_of_mem _ m))
    rw [h.2] at flag
    rcases a with ⟨b,e⟩
    have turn : Turn s b t := h.1
    cases turn with
    | top w _ => exact .top (of_win w (v.2.nodup v.1) flag) tail
    | bottom w _ => exact .bottom (of_win w v.1 flag) tail


theorem Trace.valid (r : Trace u v ds w z) (ok : Valid (u,v)) : Valid (w,z) :=
  ⟨(r.perm.1.map Cell.name).nodup ok.1,
    (r.perm.1.map Cell.name).symm.trans (ok.2.trans (r.perm.2.map Cell.name))⟩

theorem Trace.realise (r : Trace u v ds w z) (ok : Valid (u,v)) :
    ∃ as, Path (u,v) as (w,z) ∧ OnlyS as ∧ as.map Prod.fst = ds := by
  induction r with
  | nil => exact ⟨[],.nil _,by simp [OnlyS],rfl⟩
  | @top u v t w z ds h _ ih =>
    have m : Move (u,v) (false,event (u,v) false) (u,t) :=
      ⟨.top h.win (h.distinct (ok.2.nodup ok.1)),rfl⟩
    obtain ⟨as,p,o,e⟩ := ih (m.valid ok)
    refine ⟨_,.cons m p,?_,congrArg (List.cons false) e⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | f
    · exact h.flag (ok.2.nodup ok.1)
    · exact o a f
  | @bottom u v t w z ds h _ ih =>
    have m : Move (u,v) (true,event (u,v) true) (t,v) :=
      ⟨.bottom h.win (SwapDistinct (h.distinct ok.1)),rfl⟩
    obtain ⟨as,p,o,e⟩ := ih (m.valid ok)
    refine ⟨_,.cons m p,?_,congrArg (List.cons true) e⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | f
    · exact h.flag ok.1
    · exact o a f

theorem palette (ok : Valid (u,v)) :
    Palette (fun i => signAt u i == signAt v i) u v := by
  intro x hx y hy eq
  have h := signAt_mem (ok.2.nodup ok.1) hy
  rw [← eq] at h
  simp [signAt_mem ok.1 hx,h]

def ExactCost (k : Nat) (s t : State) :=
  ∃ as, Path s as t ∧ OnlyS as ∧ runs as ≤ k

theorem ExactCost.mono {k j : Nat} (p : ExactCost k s q) (h : k ≤ j) : ExactCost j s q := by
  obtain ⟨as,p,o,r⟩ := p
  exact ⟨as,p,o,Nat.le_trans r h⟩

theorem ExactCost.trans {k j : Nat} {t : State} (p : ExactCost k s q)
    (r : ExactCost j q t) : ExactCost (k+j) s t := by
  obtain ⟨as,p,a,h⟩ := p
  obtain ⟨bs,r,b,g⟩ := r
  exact ⟨_,p.append r,fun x m => (List.mem_append.mp m).elim (a x) (b x),
    Nat.le_trans (runs_append_le as bs) (Nat.add_le_add h g)⟩

theorem ExactCost.cost {k : Nat} (p : ExactCost k s q) : Cost k s q := by
  obtain ⟨_,h,_,bound⟩ := p
  exact (Cost.of_path h).mono bound

theorem Solid.bound (h : Solid (as.map Prod.fst)) : runs as ≤ 1 := by
  obtain ⟨b,k⟩ := h
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have tail := ih (fun d m => k d (List.mem_cons_of_mem _ m))
    cases as with
    | nil => exact Nat.le_refl _
    | cons c cs =>
      have eq := (k _ (List.mem_cons_self ..)).trans
        (k _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm
      rw [runs,ite_eq_left eq,Nat.zero_add]
      exact tail

theorem Trace.single (r : Trace u v ds w z) (ok : Valid (u,v)) (solid : Solid ds) :
    ExactCost 1 (u,v) (w,z) := by
  obtain ⟨as,p,o,e⟩ := r.realise ok
  exact ⟨as,p,o,Solid.bound (e ▸ solid)⟩


private theorem one_direction (k : Nat) (d : Bool) : Solid (List.replicate k d) :=
  ⟨d,fun _ m => (List.mem_replicate.mp m).2⟩

/-- One run at most per projected step, with the full expansions on
both sides of the lifted path. -/
theorem lift {i j l m : List Nat} {f g : Nat → Row} {k : Nat}
    (path : Plain.Slides k i j l m)
    (top : Table act f i) (bot : Table act g j)
    (pal : Palette act (i.flatMap f) (j.flatMap g))
    (ok : Valid (i.flatMap f, j.flatMap g)) :
    ExactCost k (i.flatMap f, j.flatMap g) (l.flatMap f, m.flatMap g) := by
  induction path with
  | nil => exact ⟨[],.nil _,by simp [OnlyS],Nat.le_refl _⟩
  | top h _ ih =>
    have trace := (block h top bot pal).1
    have first := trace.single ok (one_direction _ _)
    have tail := ih top (bot.perm h.perm) (pal.perm trace.perm.1 trace.perm.2) (trace.valid ok)
    exact (first.trans tail).mono (by omega)
  | bottom h _ ih =>
    have trace := (block h bot top pal.swap).1.swap
    have first := trace.single ok (by rw [List.map_replicate]; exact one_direction _ _)
    have tail := ih (top.perm h.perm) bot (pal.perm trace.perm.1 trace.perm.2) (trace.valid ok)
    exact (first.trans tail).mono (by omega)

theorem checkpoint {C : Nat} (dm : DayManea C) (r : Trace u v ds w z)
    (ok : Valid (u,v)) (pal : Palette act u v)
    (i : Ready act u) (j : Ready act v) (l : Ready act w) (m : Ready act z) :
    ExactCost (C * (2 * u.length)^10) (u,v) (w,z) := by
  obtain ⟨f,a,top⟩ := table_exists ok.1 i
  obtain ⟨g,c,bot⟩ := table_exists (ok.2.nodup ok.1) j
  have nd : ((names u).filter act).Nodup := List.Pairwise.filter _ ok.1
  have perm : ((names u).filter act).Perm ((names v).filter act) := ok.2.filter act
  have hlen : ((names u).filter act).length ≤ u.length := by
    simpa only [names,List.length_map] using List.length_filter_le act (names u)
  have cap : C * (2 * ((names u).filter act).length)^10 ≤ C * (2 * u.length)^10 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hlen) _)
  generalize (names u).filter act = ii at a top nd perm cap
  generalize (names v).filter act = jj at c bot perm
  dsimp only at a c
  rw [a,c] at r ok pal
  obtain ⟨k,s,t,proj,e,d⟩ := project top bot perm pal ok.1 (ok.2.nodup ok.1) l m r
  obtain ⟨n,small,short⟩ := proj.shorten dm nd perm
  have lifted := lift short top bot pal ok
  exact (show ExactCost n (u,v) (w,z) by rw [a,c,e,d]; exact lifted).mono (Nat.le_trans small cap)

theorem shorten {C : Nat} (dm : DayManea C) (r : Trace u v ds w z)
    (ok : Valid (u,v)) : ExactCost (C * (2 * u.length)^10 + 2) (u,v) (w,z) := by
  have pal := palette ok
  rcases r.initial pal with solid | ⟨i,j,a,b,p,q,ri,rj,h⟩
  · exact (r.single ok solid).mono (by omega)
  have pal' := pal.perm p.perm.1 p.perm.2
  obtain ⟨l,m,c,d,s,t,rl,rm,g⟩ := q.final pal' ri rj
  have mid := checkpoint dm s (p.valid ok) pal' ri rj rl rm
  have last := t.single (s.valid (p.valid ok)) g
  rw [p.perm.1.length_eq]
  exact ((p.single ok h).trans (mid.trans last)).mono (by omega)

end Qwe.Rauzy.Plus
