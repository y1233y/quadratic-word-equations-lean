import Qwe.PaperAppendixBase

/-!
Appendix B. Restrict the projected path to its first irreducible
component. Each full rotation lifts in one direction, even when
its losing prefix contains several positive blocks.
-/
namespace Qwe.Rauzy
namespace Plain
variable {x y k : Nat} {u v w z a b c d s t : Row}

private theorem cut_shift (r : Shift x ((y::u) ++ s) v)
    (nd : ((y::u) ++ s).Nodup) (m : x ∈ y::u) :
    ∃ c, Shift x (y::u) c ∧ v = c ++ s := by
  have form : ∃ a c, u ++ s = a ++ x::c ∧ x ≠ y ∧ v = a ++ y::x::c := by
    generalize e : (y::u) ++ s = l at r
    cases r with
    | @take j a c h =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact ⟨a,c,e.2,by rw [e.1]; exact h,by rw [e.1]⟩
  obtain ⟨a,c,e,ne,rfl⟩ := form
  have mx := (List.mem_cons.mp m).resolve_left ne
  have n : (u ++ s).Nodup := (List.nodup_cons.mp nd).2
  rw [e] at n
  have xa : x ∉ a := fun h => (List.nodup_append.mp n).2.2 _ h _ List.mem_cons_self rfl
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,_⟩|⟨l,rfl,h⟩
  · exact False.elim (xa (List.mem_append_left _ mx))
  · cases l with
    | nil => exact False.elim (xa (by simpa using mx))
    | cons i t =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,.take ne,by simp⟩

private theorem Slides.firstPart (r : Slides k (u ++ s) (v ++ t) w z)
    (nd : (u ++ s).Nodup) (pr : (u ++ s).Perm (v ++ t)) (pos : u ≠ []) (perm : u.Perm v) :
    ∃ i j, Slides k u v i j ∧ w = i ++ s ∧ z = j ++ t := by
  induction k generalizing u v with
  | zero =>
    cases r
    exact ⟨_,_,.nil _ _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil pos
    obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil
      (show v ≠ [] by intro eq; subst v; cases perm.eq_nil)
    cases r with
    | top one rest =>
      obtain ⟨c,h,rfl⟩ := cut_shift (s := t) (u := v) (y := y)
        one (pr.nodup nd) (perm.mem_iff.mp (List.mem_cons_self ..))
      obtain ⟨i,j,r,e,f⟩ := ih (u := x::u) (v := c) rest nd
        (pr.trans one.perm) pos (perm.trans h.perm)
      exact ⟨i,j,.top h r,e,f⟩
    | bottom one rest =>
      obtain ⟨c,h,rfl⟩ := cut_shift (s := s) (u := u) (y := x)
        one nd (perm.mem_iff.mpr (List.mem_cons_self ..))
      have pc := h.perm.symm.trans perm
      have ne : c ≠ [] := by intro e; subst c; cases pc.nil_eq
      obtain ⟨i,j,r,e,f⟩ := ih (u := c) (v := y::v) rest
        (one.perm.nodup nd) (one.perm.symm.trans pr) ne pc
      exact ⟨i,j,.bottom h r,e,f⟩


private theorem min_length {k : Nat} (r : Slides (k+1) u v w z) (p : u.Perm v) :
    2 ≤ u.length := by
  cases r with
  | top a _ =>
    cases a
    rw [p.length_eq]
    simp
    omega
  | bottom a _ =>
    cases a
    simp
    omega


theorem Walk.reattach (p : Walk k u v w z) (c d : Row) :
    Walk k (u ++ c) (v ++ d) (w ++ c) (z ++ d) := by
  induction p with
  | stay => exact .stay
  | top x t a b r => simpa using Walk.top x (t ++ c) a b (r ++ d)
  | bottom x t a b r => simpa using Walk.bottom x (t ++ d) a b (r ++ c)
  | join _ _ h g => exact h.join g

theorem Slides.linear {C : Nat} (bound : Appendix.LinearWalk C)
    (r : Slides k u v w z) (nd : u.Nodup) (perm : u.Perm v) :
    Walk (C * u.length) u v w z := by
  generalize hn : u.length = n
  induction n using Nat.strongRecOn generalizing u v w z with
  | ind n ih =>
    by_cases basic : NoSplit u v
    · cases k with
      | zero => cases r; exact .stay
      | succ k =>
        rw [← hn]
        exact bound ⟨nd,perm⟩ basic (min_length r perm) r.walk
    · simp only [NoSplit,Classical.not_forall] at basic
      obtain ⟨a,b,c,d,rfl,rfl,pr,nz,nc⟩ := basic
      obtain ⟨i,q,path,rfl,rfl⟩ := r.firstPart nd perm nz pr
      have ht : a.length < (a ++ c).length := by
        rw [List.length_append]
        have := List.length_pos_iff.mpr nc
        omega
      have short := ih a.length (by omega) path (List.nodup_append.mp nd).1 pr rfl
      exact (short.reattach c d).mono (Nat.mul_le_mul_left _ (by omega))

end Plain

namespace Plus
variable {u v w z : Row} {ds : List Bool} {act : Nat → Bool}

/-- The expanded prefix contains all the intervening inactive names
and their directed gaps. It passes the opposite winner in one run. -/
private theorem rotate {i : Nat} {t a b c : List Nat} {f g : Nat → Row}
    (top : Table act f (i::t)) (bot : Table act g (a ++ b ++ i::c))
    (pal : Palette act ((i::t).flatMap f) ((a ++ b ++ i::c).flatMap g))
    (nd : (names ((a ++ b ++ i::c).flatMap g)).Nodup) :
    Trace ((i::t).flatMap f) ((a ++ b ++ i::c).flatMap g)
      (List.replicate (a.flatMap g).length false)
      ((i::t).flatMap f) ((b ++ a ++ i::c).flatMap g) := by
  obtain ⟨active,x,l,hx,nx,_⟩ := top _ (List.mem_cons_self ..)
  obtain ⟨_,e,r,he,ne,_⟩ := bot i (by simp)
  have up : (i::t).flatMap f = x::(l ++ t.flatMap f) := by simp [hx]
  have src : (a ++ b ++ i::c).flatMap g =
      (a.flatMap g ++ b.flatMap g) ++ e::(r ++ c.flatMap g) := by simp [he]
  have dst : (b ++ a ++ i::c).flatMap g =
      (b.flatMap g ++ a.flatMap g) ++ e::(r ++ c.flatMap g) := by simp [he]
  rw [up,src] at pal
  rw [src] at nd
  rw [up,src,dst]
  have n : e.name = x.name := ne.trans nx.symm
  have sign : e.sign = x.sign :=
    ((pal x (List.mem_cons_self ..) e (by simp) n.symm).mpr (nx ▸ active)).symm
  apply lift_block n sign
  intro y hy eq
  simp only [names,List.map_append,List.map_cons] at nd
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_left _ (List.mem_map_of_mem hy))
    _ List.mem_cons_self (n.trans eq).symm

private theorem uniform (k : Nat) (d : Bool) : Solid (List.replicate k d) :=
  ⟨d,fun _ m => (List.mem_replicate.mp m).2⟩

theorem lift_walk {i j l m : List Nat} {f g : Nat → Row} {k : Nat}
    (path : Plain.Walk k i j l m)
    (top : Table act f i) (bot : Table act g j)
    (pal : Palette act (i.flatMap f) (j.flatMap g))
    (ok : Valid (i.flatMap f, j.flatMap g)) :
    ExactCost k (i.flatMap f, j.flatMap g) (l.flatMap f, m.flatMap g) := by
  induction path with
  | stay => exact ⟨[],.nil _,by simp [OnlyS],Nat.zero_le _⟩
  | top =>
    exact (rotate top bot pal (ok.2.nodup ok.1)).single ok (uniform _ _)
  | bottom =>
    exact (rotate bot top pal.swap ok.1).swap.single ok (by rw [List.map_replicate]; exact uniform _ _)
  | join p _ ih jh =>
    have left := ih top bot pal ok
    have up := p.perm.1.flatMap_right f
    have dn := p.perm.2.flatMap_right g
    exact left.trans (jh (top.perm p.perm.1) (bot.perm p.perm.2) (pal.perm up dn)
      ⟨(up.map Cell.name).nodup ok.1,
        (up.map Cell.name).symm.trans (ok.2.trans (dn.map Cell.name))⟩)

theorem checkpoint_linear {C : Nat} (linear : Appendix.LinearWalk C) (r : Trace u v ds w z)
    (ok : Valid (u,v)) (pal : Palette act u v)
    (i : Ready act u) (j : Ready act v) (l : Ready act w) (m : Ready act z) :
    ExactCost (C * u.length) (u,v) (w,z) := by
  obtain ⟨f,a,top⟩ := table_exists ok.1 i
  obtain ⟨g,c,bot⟩ := table_exists (ok.2.nodup ok.1) j
  have nd : ((names u).filter act).Nodup := List.Pairwise.filter _ ok.1
  have perm : ((names u).filter act).Perm ((names v).filter act) := ok.2.filter act
  have hlen : ((names u).filter act).length ≤ u.length := by
    simpa only [names,List.length_map] using List.length_filter_le act (names u)
  have cap := Nat.mul_le_mul_left C hlen
  generalize (names u).filter act = ii at a top nd perm cap
  generalize (names v).filter act = jj at c bot perm
  dsimp only at a c
  rw [a,c] at r ok pal
  obtain ⟨k,s,t,proj,e,d⟩ := project top bot perm pal ok.1 (ok.2.nodup ok.1) l m r
  have short := proj.linear linear nd perm
  have lifted := (lift_walk short top bot pal ok).mono cap
  rw [a,c,e,d]
  rw [a] at lifted
  exact lifted

theorem linear {C : Nat} (lin : Appendix.LinearWalk C) (r : Trace u v ds w z)
    (ok : Valid (u,v)) : ExactCost (C * u.length + 2) (u,v) (w,z) := by
  have pal := palette ok
  rcases r.initial pal with solid | ⟨i,j,a,b,p,q,ri,rj,h⟩
  · exact (r.single ok solid).mono (by omega)
  have pal' := pal.perm p.perm.1 p.perm.2
  obtain ⟨l,m,c,d,s,t,rl,rm,g⟩ := q.final pal' ri rj
  have mid := checkpoint_linear lin s (p.valid ok) pal' ri rj rl rm
  have last := t.single (s.valid (p.valid ok)) g
  rw [p.perm.1.length_eq]
  exact ((p.single ok h).trans (mid.trans last)).mono (by omega)


end Plus

namespace Appendix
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

theorem lemma41 (linear : LinearWalk C) : LinearRuns C := by
  intro s t as ok all p
  have pal := palette_all ok.1 all
  have r := full_trace p pal
  obtain ⟨i,j⟩ := ready_all ok.2.1
  obtain ⟨l,m⟩ := ready_all (p.distinct ok.2.1)
  exact checkpoint_linear linear r ok.1 pal i j l m

theorem linear_cost (lin : LinearWalk C) (v : Valid s) (d : Distinct s)
    (p : Path s as t) (o : OnlyS as) : Cost ((C + 2) * s.1.length) s t := by
  have path := Plus.linear lin (trace_of_path p v o) v
  obtain ⟨x,u,e,_⟩ := (ready_all d).1
  have pos : 0 < s.1.length := by rw [e]; simp
  apply path.cost.mono
  rw [Nat.add_mul]
  omega

end Appendix
end Qwe.Rauzy
