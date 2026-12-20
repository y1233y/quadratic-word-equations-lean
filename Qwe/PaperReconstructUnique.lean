import Qwe.PaperReconstruct
import Qwe.RootAux
import Qwe.ChainsMerge
import Qwe.EquivalentExpand

/-! §6.1. Uniqueness for a fixed frame. Recover the common start and
the second head from (L,a), read the rows on the fixed points, then
identify names and choose reference signs from the upper row. -/
namespace Qwe.Rauzy.Diagram.Reconstruct
open Trace

variable {F : Frame} {s t : State} {m n : Place} {b : Bool} {x y : Cell} {u v : Row}

private theorem zmem (p : Trace.Good F m s) : F.root ∈ F.points :=
  (p.aux false).support.mem_iff.mp List.mem_cons_self

theorem tips (p : Trace.Good F m s) (q : Trace.Good F n t)
    (same : ∀ x ∈ F.points, A F m s true x = A F n t true x)
    (eq : tip F m s false = tip F n t false) :
    (∀ b, tip F m s b = tip F n t b) ∧ origin F m s = origin F n t := by
  have old : A F m s true (tip F m s false) = origin F m s :=
    (p.aux true).get ((p.aux true).paired (p.head_member true)).2
  have new : A F n t true (tip F n t false) = origin F n t :=
    (q.aux true).get ((q.aux true).paired (q.head_member true)).2
  refine ⟨?_,?_⟩
  · intro b
    cases b
    · exact eq
    · rw [←p.own,←q.own,same _ (zmem p)]
  · rw [←old,←new,same _ (p.tip_mem false),eq]

theorem auxiliary_eq (p : Trace.Good F m s) (q : Trace.Good F n t)
    (same : ∀ x ∈ F.points, A F m s true x = A F n t true x)
    (eq : tip F m s false = tip F n t false) (b : Bool) :
    ∀ x ∈ F.points, A F m s b x = A F n t b x := by
  cases b
  case true => exact same
  obtain ⟨heads,orig⟩ := tips p q same eq
  intro x hx
  by_cases z : x = F.root
  · rw [z,p.own,q.own,eq]
  by_cases h : x = origin F m s
  · rw [h,p.other,orig,q.other,heads]
  by_cases j : ∃ i, x = tip F m s i
  · obtain ⟨i,rfl⟩ := j
    cases i
    · have a : A F m s false (tip F m s false) = F.root :=
        (p.aux false).get (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [a,eq]
      exact ((q.aux false).get (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    · have c : A F m s false (tip F m s true) = origin F m s :=
        (p.aux false).get ((p.aux false).paired (p.head_member false)).2
      rw [c,orig,heads]
      exact ((q.aux false).get ((q.aux false).paired (q.head_member false)).2).symm
  rw [←p.agree false hx z h (fun i e => j ⟨i,e⟩)]
  rw [←q.agree false hx z (fun e => h (e.trans orig.symm))
    (fun i e => j ⟨i,e.trans (heads i).symm⟩)]
  exact same x hx

private def record (m : Place) (c : Cell) : Arc := (entry m c,exit m c,c.gap)

private theorem tail_front (q : Trace.Good F m s) (b : Bool) (x : Cell) (u : Row)
    (sub : pairs m (x::u) ⊆ auxiliary m F.root (side s b)) :
    A F m s b (entry m x) = exit m x ∧ entry m x ∈ F.points := by
  have hit : (entry m x,exit m x) ∈ auxiliary m F.root (side s b) := by
    apply sub
    apply List.mem_flatMap.mpr
    refine ⟨x.name,List.mem_cons_self,?_⟩
    cases d : x.sign <;> simp [entry,exit,mates,d]
  exact ⟨(q.aux b).get hit,(q.aux b).support.mem_iff.mp
    (List.mem_map_of_mem (f := Prod.fst) hit)⟩

private theorem read_again (p : Trace.Good F m s) (q : Trace.Good F n t) (b : Bool)
    (same : ∀ x ∈ F.points, A F m s b x = A F n t b x)
    (left : gaps m F.root u ⊆ F.row b) (right : gaps n F.root v ⊆ F.row b)
    (next₁ : pairs m u.tail ⊆ auxiliary m F.root (side s b))
    (next₂ : pairs n v.tail ⊆ auxiliary n F.root (side t b))
    (start : initial m F.root u = initial n F.root v)
    (finish : front m F.root u = front n F.root v) (len : u.length = v.length) :
    u.map (record m) = v.map (record n) := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      have g : (exit m x, initial m F.root u, x.gap) ∈ F.row b := left List.mem_cons_self
      have k : (exit n y, initial n F.root v, y.gap) ∈ F.row b := right List.mem_cons_self
      change entry m x = entry n y at start
      change exit m x = exit n y at finish
      have lab : x.gap = y.gap := by rw [←get_label (p.reg.row_nodup b) g,←get_label (p.reg.row_nodup b) k,finish]
      have nx : initial m F.root u = initial n F.root v := by
        have a := (p.gaps b).get (List.mem_map_of_mem (f := fun w : Arc => (w.1,w.2.1)) g)
        have c := (p.gaps b).get (List.mem_map_of_mem (f := fun w : Arc => (w.1,w.2.1)) k)
        dsimp only at a c
        rw [←a,←c,finish]
      rw [List.map_cons,List.map_cons]
      apply congr (congrArg List.cons (show record m x = record n y from by
        simp [record,start,finish,lab]))
      cases u with
      | nil => cases v <;> first | rfl | simp at len
      | cons c u =>
        cases v with
        | nil => simp at len
        | cons d v =>
          have a := tail_front p b c u next₁
          have w := tail_front q b d v next₂
          change entry m c = entry n d at nx
          have ex : exit m c = exit n d := by rw [←a.1,←w.1,same _ a.2,nx]
          exact ih (fun _ e => left (List.mem_append_right _ e))
            (fun _ e => right (List.mem_append_right _ e))
            (fun _ e => next₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
            (fun _ e => next₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
            nx ex (Nat.succ.inj len)


/-- A choice of names and reference signs from the upper row. -/
private theorem correspondence (e : u.map (record m) = v.map (record n))
    (d : (names u).Nodup) : ∃ (f : Nat → Nat) (w : Nat → Bool),
       ∀ i ∈ names u, f i ∈ names v ∧ ∀ j : Bool, n (f i) (j != w i) = m i j := by
  induction u generalizing v with
  | nil => exact ⟨id,fun _ => false,by simp [names]⟩
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨st,fn,_⟩ := (show entry m x = entry n y ∧ exit m x = exit n y ∧ x.gap = y.gap by
        simpa only [record,Prod.mk.injEq] using a)
      obtain ⟨no,tail⟩ := List.nodup_cons.mp d
      obtain ⟨f,w,ok⟩ := ih b tail
      refine ⟨fun i => if i = x.name then y.name else f i,
        fun i => if i = x.name then x.sign != y.sign else w i,?_⟩
      intro i h
      rcases List.mem_cons.mp h with rfl | r
      · simp only [ite_true]
        refine ⟨List.mem_cons_self,?_⟩
        intro j
        cases si : x.sign <;> cases sj : y.sign <;> cases j <;>
          simp only [entry,exit,si,sj,Bool.not_false,Bool.not_true] at st fn <;>
          first | exact st.symm | exact fn.symm
      · have k : i ≠ x.name := fun a => no (a ▸ r)
        simp only [ite_eq_right k]
        exact ⟨List.mem_cons_of_mem _ (ok _ r).1,(ok _ r).2⟩

private theorem separate (q : Trace.Good F n t) {i : Nat} (hi : i ∈ names t.1) :
    n i false ≠ n i true := by
  obtain ⟨x,y,u,v,ex,_,_⟩ := opposed q.d false
  change t.1 = x::u at ex
  rw [ex] at hi
  rcases List.mem_cons.mp hi with rfl | f
  · have ne := q.tip_ne_origin false
    change front n F.root t.1 ≠ initial n F.root t.1 at ne
    rw [ex,front,initial,exit,entry] at ne
    cases d : x.sign <;> rw [d] at ne
    · exact ne.symm
    · exact ne
  · have hit : (n i false,n i true) ∈ auxiliary n F.root (side t false) := by
      change _ ∈ auxiliary n F.root t.1
      rw [ex]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,f,List.mem_cons_self⟩)
    exact ((q.aux false).paired hit).1

private theorem record_unique (q : Trace.Good F n t)
    (hx : x.name ∈ names t.1) (hy : y.name ∈ names t.1)
    (e : record n x = record n y) : x = y := by
  obtain ⟨st,fn,g⟩ := (show entry n x = entry n y ∧ exit n x = exit n y ∧ x.gap = y.gap by
    simpa only [record,Prod.mk.injEq] using e)
  have pair : x.name = y.name ∧ x.sign = y.sign := by
    by_cases h : entry n x = origin F n t
    · have diff : exit n x ≠ origin F n t := by
        rw [←h,exit,entry]
        cases x.sign
        · exact (separate q hx).symm
        · exact separate q hx
      have k := Chains.Merge.pin_inj q.dis q.reg hx hy diff fn
      exact ⟨k.1,by simpa using k.2⟩
    · exact Chains.Merge.pin_inj q.dis q.reg hx hy h st
  cases x; cases y
  simpa only [Cell.mk.injEq] using (show _ ∧ _ ∧ _ from And.intro pair.1 (And.intro pair.2 g))

private theorem restore (q : Trace.Good F n t)
    (e : u.map (record m) = v.map (record n))
    {f : Nat → Nat} {w : Nat → Bool}
    (ok : ∀ i ∈ names u, f i ∈ names t.1 ∧ ∀ j : Bool, n (f i) (j != w i) = m i j)
    (vs : names v ⊆ names t.1) :
    u.map (paint f w) = v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨mem,identify⟩ := ok x.name List.mem_cons_self
      have step : record n (paint f w x) = record m x := by
        have ex : exit n (paint f w x) = exit m x := by
          rw [exit,exit,←identify (!x.sign)]
          change n (f x.name) (!(x.sign != w x.name)) = _
          cases x.sign <;> cases w x.name <;> rfl
        have en : entry n (paint f w x) = entry m x := identify x.sign
        rw [record,record,en,ex]; rfl
      rw [List.map_cons,record_unique q (x := paint f w x) mem (vs List.mem_cons_self) (step.trans a)]
      exact congrArg (List.cons y) (ih b (fun _ m => ok _ (List.mem_cons_of_mem _ m))
        (fun _ m => vs (List.mem_cons_of_mem _ m)))


private theorem recovery (p : Trace.Good F m s) (q : Trace.Good F n t)
    (same : ∀ x ∈ F.points, A F m s true x = A F n t true x)
    (tipEq : tip F m s false = tip F n t false) (b : Bool) :
    (side s b).map (record m) = (side t b).map (record n) := by
  obtain ⟨heads,orig⟩ := tips p q same tipEq
  apply read_again p q b (auxiliary_eq p q same tipEq b)
    (p.dis.row b).subset (q.dis.row b).subset
    (fun _ m => List.mem_append_right _ m)
    (fun _ m => List.mem_append_right _ m)
    ((Trace.first p.dis b).trans (orig.trans (Trace.first q.dis b).symm)) (heads b)
  have h := ((p.dis.row b).trans (q.dis.row b).symm).length_eq
  rw [gaps_length,gaps_length] at h
  omega

/-- For fixed gap matchings, directed labels and root, L on the point
set and the top finishing point a determine both signed rows up to a
single common renaming and choice of reference signs. -/
theorem unique (p : Trace.Good F m s) (q : Trace.Good F n t)
    (same : ∀ x ∈ F.points, A F m s true x = A F n t true x)
    (tipEq : tip F m s false = tip F n t false) : Equivalent s t := by
  have up : s.1.map (record m) = t.1.map (record n) := recovery p q same tipEq false
  have down : s.2.map (record m) = t.2.map (record n) := recovery p q same tipEq true
  obtain ⟨f,w,h⟩ := correspondence up p.v.1
  have e : rename f w s = t := Prod.ext (restore q up h (List.Subset.refl _))
    (restore q down (fun i m => h i (p.v.2.mem_iff.mpr m)) q.v.2.symm.subset)
  have vt : Valid (rename f w s) := e.symm ▸ q.v
  exact e ▸ Lift.local_equiv p.v vt

end Qwe.Rauzy.Diagram.Reconstruct
