import Qwe.PositiveTrace

/-!
# Projection onto the positive names (§13.4)

Each retained occurrence owns a block containing its entire directed
gap followed by the maximal sequence of inactive cells. The same table
is used before and after every complete projected move.
-/
namespace Qwe.Rauzy.Plus

def Table (act : Nat → Bool) (f : Nat → Row) (u : List Nat) : Prop :=
  ∀ i ∈ u, act i = true ∧
    ∃ x p, f i = x::p ∧ x.name = i ∧ (∀ y ∈ p, act y.name = false)

variable {i j : Nat} {u v a c : List Nat} {f g : Nat → Row} {act : Nat → Bool}
  {w z : Row} {ds : List Bool}

theorem Table.perm (h : Table act f u) (p : u.Perm v) : Table act f v :=
  fun _ m => h _ (p.mem_iff.mpr m)

private theorem same_flat (u : List Nat) (a : ∀ i ∈ u, f i = g i) : u.flatMap f = u.flatMap g := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.flatMap_cons,List.flatMap_cons,a i (List.mem_cons_self ..)]
    exact congrArg (g i ++ ·) (ih (fun j m => a _ (List.mem_cons_of_mem _ m)))

private theorem partition (act : Nat → Bool) (w : Row) (nd : (names w).Nodup) :
    ∃ (p : Row) (f : Nat → Row), (∀ y ∈ p, act y.name = false) ∧
      w = p ++ ((names w).filter act).flatMap f ∧ Table act f ((names w).filter act) := by
  induction w with
  | nil => exact ⟨[],fun _ => [],by simp,rfl,by simp [Table,names]⟩
  | cons x w ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨p,f,hidden,e,h⟩ := ih tail
    change ∃ p f, (∀ y ∈ p, act y.name = false) ∧
      x::w = p ++ ((x.name::names w).filter act).flatMap f ∧
      Table act f ((x.name::names w).filter act)
    cases active : act x.name with
    | false =>
      simp only [List.filter_cons,active,Bool.false_eq_true,ite_false]
      exact ⟨x::p,f,by simp [active]; exact hidden,congrArg (List.cons x) e,h⟩
    | true =>
      simp only [List.filter_cons,active,ite_true]
      let g := fun i => if i = x.name then x::p else f i
      have unchanged (i) (m : i ∈ (names w).filter act) : g i = f i := by
        have ne : i ≠ x.name := fun e => fresh (e ▸ (List.mem_filter.mp m).1)
        simp [g,ne]
      refine ⟨[],g,by simp,?_,?_⟩
      · rw [List.nil_append,List.flatMap_cons,same_flat _ unchanged]
        simpa [g] using congrArg (List.cons x) e
      · intro i m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨active,x,p,by simp [g],rfl,hidden⟩
        · rw [unchanged i m]
          exact h i m

theorem table_exists (nd : (names w).Nodup) (ready : Ready act w) :
    ∃ f : Nat → Row, w = ((names w).filter act).flatMap f ∧ Table act f ((names w).filter act) := by
  obtain ⟨p,f,hidden,e,h⟩ := partition act w nd
  cases p with
  | nil => exact ⟨f,e,h⟩
  | cons x p =>
    obtain ⟨i,t,eq,active⟩ := ready
    rw [eq] at e
    have hx : i = x := (List.cons.inj e).1
    rw [hx,hidden x (List.mem_cons_self ..)] at active
    contradiction


/-- A single projected rotation lifts to a nonempty interval won by
one row. Conversely a real route starting with that winning row and
ending with active heads must complete exactly this block. -/
theorem block {r : List Nat} (one : Plain.Shift i v r)
    (top : Table act f (i::u)) (bot : Table act g v)
    (pal : Palette act ((i::u).flatMap f) (v.flatMap g)) :
    Trace ((i::u).flatMap f) (v.flatMap g)
      (List.replicate (g (v.headD 0)).length false) ((i::u).flatMap f) (r.flatMap g) ∧
    (∀ ds w z, (names (v.flatMap g)).Nodup →
      Trace ((i::u).flatMap f) (v.flatMap g) (false::ds) w z → Ready act z →
      ∃ es, es.length ≤ ds.length ∧ Trace ((i::u).flatMap f) (r.flatMap g) es w z) := by
  cases one with
  | @take j a c diff =>
    obtain ⟨ai,x,l,hx,nx,_⟩ := top i (List.mem_cons_self ..)
    obtain ⟨_,y,p,hy,ny,hidden⟩ := bot j (List.mem_cons_self ..)
    obtain ⟨_,e,t,he,ne,_⟩ := bot i (by simp)
    let tail := t ++ c.flatMap g
    let win := l ++ u.flatMap f
    let between := a.flatMap g
    have src : (j :: (a ++ i :: c)).flatMap g = (((y::p) ++ between) ++ e::tail) := by
      simp [hy,he,between,tail]
    have dst : (a ++ j :: i :: c).flatMap g = ((between ++ (y::p)) ++ e::tail) := by
      simp [hy,he,between,tail]
    have up : (i::u).flatMap f = x::win := by simp [win,hx]
    rw [src,up] at pal
    rw [src,up,dst,List.headD_cons,hy]
    have actx : act x.name = true := nx ▸ ai
    have d : x.name ≠ y.name := by rw [nx,ny]; exact diff
    have n : e.name = x.name := ne.trans nx.symm
    have sign : e.sign = x.sign :=
      ((pal x (List.mem_cons_self ..) e (by simp) n.symm).mpr actx).symm
    refine ⟨lift_block n sign ?_,fun _ _ _ nd h endpt =>
      force_block n sign d actx hidden nd pal h endpt⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mt
    · exact d
    · intro eq
      rw [eq,hidden _ mt] at actx
      contradiction

private theorem turn {r : List Nat} (top : Table act f r) (bot : Table act g v)
    (perm : r.Perm v) (spin : Spin (r.flatMap f) (v.flatMap g) w) :
    ∃ i u t, r = i::u ∧ Plain.Shift i v t := by
  cases r with
  | nil => cases spin
  | cons i u =>
    cases v with
    | nil => cases perm.eq_nil
    | cons j v =>
      obtain ⟨_,x,l,hx,nx,_⟩ := top _ (List.mem_cons_self ..)
      obtain ⟨_,y,p,hy,ny,_⟩ := bot _ (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_cons,hx,hy,List.cons_append,List.cons_append] at spin
      have d : i ≠ j := by
        rw [← nx,← ny]
        generalize l ++ u.flatMap f = ll at spin
        generalize p ++ v.flatMap g = pp at spin
        cases spin with
        | take diff _ _ => exact diff
      obtain ⟨a,c,e⟩ := List.mem_iff_append.mp
        ((List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_self ..))).resolve_left d)
      exact ⟨i,u,a ++ j :: i :: c,rfl,by rw [e]; exact .take d⟩


private theorem consume (top : Table act f u) (bot : Table act g v)
    (perm : u.Perm v) (pal : Palette act (u.flatMap f) (v.flatMap g))
    (nd : (names (v.flatMap g)).Nodup) (endpt : Ready act z)
    (s : Trace (u.flatMap f) (v.flatMap g) (false::ds) w z) :
    ∃ i l t es, u = i::l ∧ Plain.Shift i v t ∧ es.length ≤ ds.length ∧
      Trace (u.flatMap f) (t.flatMap g) es w z := by
  have move : ∃ q, Spin (u.flatMap f) (v.flatMap g) q := by
    cases s with
    | top h _ => exact ⟨_,h⟩
  obtain ⟨q,k⟩ := move
  obtain ⟨i,l,t,rfl,h⟩ := turn top bot perm k
  obtain ⟨es,le,r⟩ := (block h top bot pal).2 ds w z nd s endpt
  exact ⟨i,l,t,es,rfl,h,le,r⟩

/-- Project between checkpoints. The conclusion uses the very same two
tables that describe the source, giving the exact endpoint on expansion. -/
theorem project (top : Table act f u) (bot : Table act g v)
    (perm : u.Perm v) (pal : Palette act (u.flatMap f) (v.flatMap g))
    (nd1 : (names (u.flatMap f)).Nodup) (nd2 : (names (v.flatMap g)).Nodup)
    (rw1 : Ready act w) (rw2 : Ready act z)
    (s : Trace (u.flatMap f) (v.flatMap g) ds w z) :
    ∃ k a c, Plain.Slides k u v a c ∧ w = a.flatMap f ∧ z = c.flatMap g := by
  generalize hn : ds.length = n
  induction n using Nat.strongRecOn generalizing u v ds with
  | ind n ih =>
    cases ds with
    | nil =>
      cases s
      exact ⟨0,u,v,.nil _ _,rfl,rfl⟩
    | cons b ds =>
      rw [List.length_cons] at hn
      cases b with
      | false =>
        obtain ⟨i,l,t,es,rfl,h,small,r⟩ := consume top bot perm pal nd2 rw2 s
        have p := (h.perm.flatMap_right g)
        obtain ⟨k,a,c,path,e,d⟩ := ih _ (show es.length < n by omega)
          top (bot.perm h.perm) (perm.trans h.perm) (pal.perm .rfl p)
          nd1 ((p.map Cell.name).nodup nd2) r rfl
        exact ⟨k+1,a,c,.top h path,e,d⟩
      | true =>
        obtain ⟨i,l,t,es,rfl,h,small,r⟩ := consume bot top perm.symm pal.swap nd1 rw1 s.swap
        have p := (h.perm.flatMap_right f)
        rw [List.length_map] at small
        obtain ⟨k,a,c,path,e,d⟩ := ih _
          (show (es.map Bool.not).length < n by rw [List.length_map]; omega)
          (top.perm h.perm) bot (h.perm.symm.trans perm) (pal.perm p .rfl)
          ((p.map Cell.name).nodup nd1) nd2 r.swap rfl
        exact ⟨k+1,a,c,.bottom h path,e,d⟩

end Qwe.Rauzy.Plus
