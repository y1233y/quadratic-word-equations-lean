import Qwe.Rauzy

namespace Qwe.Rauzy

variable {s t u : State} {a : Act} {as bs : List Act} {k l : Nat}

theorem signAt_cons (x : Cell) (u : Row) (i : Nat) :
    signAt (x::u) i = if i = x.name then x.sign else signAt u i := by
  by_cases h : i = x.name
  · simp [signAt,h]
  · simp [signAt,h,Ne.symm h]

theorem signAt_mem {u : Row} {x : Cell} (nd : (names u).Nodup) (m : x ∈ u) :
    signAt u x.name = x.sign := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [signAt_cons]
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · have ne : x.name ≠ a.name := fun e => fresh (List.mem_map.mpr ⟨x,m,e⟩)
      exact (ite_eq_right ne).trans (ih tail m)

private theorem signAt_out {u : Row} {i : Nat} (no : i ∉ names u) : signAt u i = false := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [names,List.map_cons,List.mem_cons,not_or] at no
    rw [signAt_cons,ite_eq_right no.1,ih no.2]

private theorem sigs {v v' : Row} (p : (names v).Perm (names v'))
    (nd : (names v).Nodup) (f : Nat → Bool)
    (old : ∀ i, i ∉ names v → f i = false)
    (ok : ∀ c ∈ v', f c.name = c.sign) : signAt v' = f := by
  funext i
  by_cases h : i ∈ names v'
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    exact (signAt_mem (p.nodup nd) m).trans (ok _ m).symm
  · exact (signAt_out h).trans (old i (fun z => h (p.mem_iff.mp z))).symm

theorem Win.order {u v v' : Row} (m : Win u v v') : (names v).Perm (names v') := by
  cases m with
  | pos => exact (List.perm_middle.symm.map Cell.name)
  | @neg x y g w u v diff =>
    simp only [names,List.map_cons,List.map_append]
    simpa [names] using (List.perm_middle (a := y.name) (l₁ := names u ++ [x.name]) (l₂ := names v)).symm


theorem Win.project {u v v' : Row} (m : Win u v v') (nd : (names v).Nodup) :
    Negative.Win (strip u) (strip v) (event (u,v) false) (strip v') := by
  have p := m.order
  cases m with
  | @pos x y g w u v diff =>
    let z : Cell := ⟨x.name,x.sign,g⟩
    let t := signAt (y::(u ++ z::v))
    have eq : signAt (u ++ y::z::v) = t := by
      apply sigs p nd _ (fun _ h => signAt_out h)
      intro c m
      exact signAt_mem nd (List.perm_middle.mem_iff.mp m)
    have same : signAt (x::w) x.name = t x.name := by
      rw [signAt_cons,ite_eq_left rfl]
      exact (signAt_mem (x := z) nd (by simp [z])).symm
    have raw := Negative.Win.pos (x := x.name) (y := y.name) (w := names w)
      (u := names u) (v := names v) diff same
    change Negative.Win _ _ _ ⟨_,signAt (u ++ y::z::v)⟩
    rw [eq]
    simpa only [strip,names,event,List.map_cons,List.map_append,List.headD_cons,
      t,z,Bool.false_eq_true,ite_false] using raw
  | @neg x y g w u v diff =>
    let z : Cell := ⟨x.name,!x.sign,g⟩
    let t := signAt (y::(u ++ z::v))
    let z' : Cell := ⟨x.name,!x.sign,Signed.bar y.gap⟩
    let y' : Cell := ⟨y.name,!y.sign,g⟩
    let t' := fun i => if i = y.name then !(t i) else t i
    have same : signAt (x::w) x.name ≠ t x.name := by
      have h : t x.name = (!x.sign) := signAt_mem (x := z) nd (by simp [z])
      rw [signAt_cons,ite_eq_left rfl,h]; simp
    have eq : signAt (u ++ z'::y'::v) = t' := by
      apply sigs p nd
      · intro i h
        have no : i ≠ y.name := fun e => h (by simp [names,e])
        exact (ite_eq_right no).trans (signAt_out h)
      · intro c m
        have aux : ∀ a ∈ u ++ z::v, t' a.name = a.sign := by
          intro a ha
          have no : a.name ≠ y.name :=
            fun e => (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨a,ha,e⟩)
          exact (ite_eq_right no).trans (signAt_mem nd (List.mem_cons_of_mem y ha))
        simp only [List.mem_append,List.mem_cons] at m
        rcases m with h | rfl | rfl | h
        · exact aux c (by simp [h])
        · exact aux z (by simp)
        · simp [t',t,signAt_cons]
        · exact aux c (by simp [h])
    have raw := Negative.Win.neg (x := x.name) (y := y.name) (w := names w)
      (u := names u) (v := names v) diff same
    change Negative.Win _ _ _ ⟨_,signAt (u ++ z'::y'::v)⟩
    rw [eq]
    simpa only [strip,names,event,List.map_cons,List.map_append,List.headD_cons,
      t',t,z,z',y',Bool.false_eq_true,ite_false] using raw


theorem Move.forget (m : Move s a t) (v : Valid s) :
    Negative.Move (Rauzy.forget s) a.2 (Rauzy.forget t) := by
  rcases a with ⟨b,e⟩
  change Turn s b t ∧ e = event s b at m
  obtain ⟨turn,rfl⟩ := m
  cases turn with
  | top h ok => exact .top (h.project (v.2.nodup v.1)) ok
  | bottom h ok => exact .bottom (h.project v.1) ok

theorem Turn.order {b : Bool} (m : Turn s b t) :
    (names s.1).Perm (names t.1) ∧ (names s.2).Perm (names t.2) := by
  cases m with
  | top h _ => exact ⟨.rfl,h.order⟩
  | bottom h _ => exact ⟨h.order,.rfl⟩

theorem Move.valid (m : Move s a t) (v : Valid s) : Valid t := (m.forget v).valid v
theorem Move.distinct (m : Move s a t) : Distinct t := by
  rcases a with ⟨b,e⟩
  have h : Turn s b t := m.1
  cases h with
  | top _ h | bottom _ h => exact h

theorem Path.valid (p : Path s as t) (v : Valid s) : Valid t := by
  induction p with
  | nil => exact v
  | cons h _ ih => exact ih (h.valid v)

theorem Path.distinct (p : Path s as t) (d : Distinct s) : Distinct t := by
  induction p with
  | nil => exact d
  | cons h _ ih => exact ih h.distinct

theorem Path.forget (p : Path s as t) (v : Valid s) :
    Negative.Path (Rauzy.forget s) (as.map Prod.snd) (Rauzy.forget t) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.forget v) (ih (h.valid v))

theorem Path.order (p : Path s as t) :
    (names s.1).Perm (names t.1) ∧ (names s.2).Perm (names t.2) := by
  induction p with
  | nil => exact ⟨.rfl,.rfl⟩
  | cons h _ ih => exact ⟨h.1.order.1.trans ih.1,h.1.order.2.trans ih.2⟩

theorem Path.length (p : Path s as t) : s.1.length = t.1.length := by
  simpa [names] using p.order.1.length_eq

theorem Path.append (p : Path s as t) (q : Path t bs u) : Path s (as ++ bs) u := by
  induction p with
  | nil => exact q
  | cons m _ ih => exact .cons m (ih q)

theorem runs_le_length (as : List Act) : runs as ≤ as.length := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases as with
    | nil => exact Nat.le_refl _
    | cons b bs => rw [runs,List.length_cons]; split <;> omega

theorem runs_append_le (as bs : List Act) : runs (as ++ bs) ≤ runs as + runs bs := by
  induction as with
  | nil => simp [runs]
  | cons a as ih =>
    cases as with
    | nil =>
      cases bs with
      | nil => exact Nat.le_refl _
      | cons b bs =>
        rw [List.cons_append,List.nil_append,runs,runs]
        split <;> omega
    | cons b cs =>
      rw [List.cons_append,List.cons_append,runs,show runs (a::b::cs) = (if a.1 = b.1 then 0 else 1) + runs (b::cs) from rfl]
      simp only [List.cons_append] at ih
      omega


private theorem move_within {x y k : Nat} {w u v : List Nat}
    (nd : (y :: (u ++ x :: v)).Nodup) (hk : 0 < k)
    (p : ((x::w).take k).Perm ((y::(u++x::v)).take k)) :
    let z := y :: (u ++ [x])
    ∀ l : List Nat, z.Perm l → ((x::w).take k).Perm ((l ++ v).take k) := by
  intro z l perm
  have large : (y::u).length < k := by
    apply Nat.lt_of_not_ge
    intro h
    have mem : x ∈ ((y::u) ++ x::v).take k := p.mem_iff.mp (by cases k <;> simp_all only [Nat.lt_irrefl,List.take_succ_cons,List.mem_cons,true_or])
    rw [List.take_append_of_le_length h] at mem
    have t := List.take_subset k (y::u) mem
    exact (List.nodup_append.mp (show ((y::u) ++ x::v).Nodup from nd)).2.2
      _ t x (by simp) rfl
  have bound : z.length ≤ k := by simp [z] at *; omega
  have len := perm.length_eq
  apply p.trans
  rw [show y::(u++x::v) = z ++ v from by simp [z],List.take_append,List.take_append,
      List.take_of_length_le bound,List.take_of_length_le (show l.length ≤ k by omega),len]
  exact perm.append_right _

/-- An ordinary move preserves every common prefix set. -/
theorem Win.common {u v v' : Row} (m : Win u v v') (nd : (names v).Nodup)
    (hk : 0 < k) (p : ((names u).take k).Perm ((names v).take k)) :
    ((names u).take k).Perm ((names v').take k) := by
  cases m with
  | @pos x y g w u v h =>
    simp only [names,List.map_cons,List.map_append] at p nd ⊢
    have z := move_within nd hk p (names u ++ y.name :: [x.name]) List.perm_middle.symm
    simpa [names] using z
  | @neg x y g w u v h =>
    simp only [names,List.map_cons,List.map_append] at p nd ⊢
    have z := move_within nd hk p ((names u ++ [x.name]) ++ [y.name]) (by
      simpa [names] using (List.perm_middle (a := y.name) (l₁ := names u ++ [x.name]) (l₂ := [])).symm)
    simpa [names] using z

theorem Move.common (m : Move s a t) (v : Valid s) (hk : 0 < k)
    (p : ((names s.1).take k).Perm ((names s.2).take k)) :
    ((names t.1).take k).Perm ((names t.2).take k) := by
  rcases a with ⟨b,e⟩
  have h : Turn s b t := m.1
  cases h with
  | top h _ => exact h.common (v.2.nodup v.1) hk p
  | bottom h _ => exact (h.common v.1 hk p.symm).symm

theorem Move.irred (m : Move s a t) (v : Valid s) (h : Irred t) : Irred s := by
  have len : s.1.length = t.1.length := by simpa [names] using m.1.order.1.length_eq
  exact fun i hi li p => h i hi (by omega) (m.common v hi p)

theorem Path.irred (p : Path s as t) (v : Valid s) (h : Irred t) : Irred s := by
  induction p with
  | nil => exact h
  | cons m _ ih => exact m.irred v (ih (m.valid v) h)

theorem names_paint (r : Row) (f : Nat → Nat) (d : Nat → Bool) :
    names (r.map (paint f d)) = (names r).map f := by
  simp [names,List.map_map,Function.comp_def,paint]

theorem Equivalent.refl (s : State) : Equivalent s s := by
  refine ⟨id,fun _ => false,fun _ _ h => h,fun y => ⟨y,rfl⟩,?_⟩
  have h : paint id (fun _ => false) = id := by funext x; simp [paint]
  simp [rename,h]

theorem rename_comp (f g : Nat → Nat) (d e : Nat → Bool) (s : State) :
    rename g e (rename f d s) = rename (g ∘ f) (fun i => d i != e (f i)) s := by
  have eq : paint g e ∘ paint f d = paint (g ∘ f) (fun i => d i != e (f i)) := by
    funext x
    simp only [Function.comp_apply,paint]
    cases x.sign <;> cases d x.name <;> cases e (f x.name) <;> rfl
  simp [rename,List.map_map,eq]

theorem Equivalent.trans (h : Equivalent s t) (j : Equivalent t u) : Equivalent s u := by
  obtain ⟨f,d,hf,sf,rfl⟩ := h
  obtain ⟨g,e,hg,sg,rfl⟩ := j
  refine ⟨g ∘ f,fun i => d i != e (f i),fun x y h => hf _ _ (hg _ _ h),?_,(rename_comp ..).symm⟩
  intro y
  obtain ⟨z,rfl⟩ := sg y
  obtain ⟨x,rfl⟩ := sf z
  exact ⟨x,rfl⟩

theorem Equivalent.symm (h : Equivalent s t) : Equivalent t s := by
  obtain ⟨f,d,hf,sf,rfl⟩ := h
  let g := fun i => Classical.choose (sf i)
  have fg : ∀ i, f (g i) = i := fun i => Classical.choose_spec (sf i)
  have gf : ∀ i, g (f i) = i := fun i => hf _ _ (fg (f i))
  refine ⟨g,d ∘ g,fun x y e => by simpa [fg] using congrArg f e,fun y => ⟨f y,gf y⟩,?_⟩
  rw [rename_comp]
  have hh : paint (g ∘ f) (fun i => d i != (d ∘ g) (f i)) = id := by
    funext x
    simp [paint,gf]
  unfold rename
  rw [hh]
  simp

variable {f : Nat → Nat}
theorem Distinct.rename (h : Distinct s) (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    Distinct (Rauzy.rename f d s) := by
  obtain ⟨x,y,u,v,hx,hy,ne⟩ := h
  change names s.1 = _ at hx
  change names s.2 = _ at hy
  refine ⟨f x,f y,u.map f,v.map f,?_,?_,fun he => ne (hf _ _ he)⟩ <;>
    simp [forget,strip,Rauzy.rename,names_paint,hx,hy]

theorem Valid.rename (h : Valid s) (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    Valid (Rauzy.rename f d s) := by
  simp only [Valid,Rauzy.rename,names_paint]
  exact ⟨List.Pairwise.map f (fun a b n e => n (hf a b e)) h.1,h.2.map f⟩

theorem Win.rename {r q q' : Row} (h : Win r q q')
    (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    Win (r.map (paint f d)) (q.map (paint f d)) (q'.map (paint f d)) := by
  have neg (a b : Bool) : ((!a) != b) = !(a != b) := by cases a <;> cases b <;> rfl
  cases h with
  | pos n =>
    simp only [List.map_cons,List.map_append,paint]
    exact Win.pos (fun e => n (hf _ _ e))
  | neg n =>
    simp only [List.map_cons,List.map_append,paint,neg]
    exact Win.neg (fun e => n (hf _ _ e))

theorem Turn.rename {b : Bool} (h : Turn s b t)
    (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    Turn (Rauzy.rename f d s) b (Rauzy.rename f d t) := by
  cases h with
  | top w ok => exact Turn.top (w.rename hf d) (ok.rename hf d)
  | bottom w ok => exact Turn.bottom (w.rename hf d) (ok.rename hf d)

theorem Path.transport (p : Path s as t) (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    ∃ bs, Path (rename f d s) bs (rename f d t) ∧ bs.map Prod.fst = as.map Prod.fst := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons s t u a as m _ ih =>
    obtain ⟨bs,p,e⟩ := ih
    exact ⟨(a.1,event (rename f d s) a.1)::bs,.cons ⟨m.1.rename hf d,rfl⟩ p,
        congrArg (List.cons _) e⟩

theorem runs_eq (h : as.map Prod.fst = bs.map Prod.fst) : runs as = runs bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨e,e'⟩ := List.cons.inj h
      have ih' := ih e'
      cases as <;> cases bs <;> simp_all only [List.map_nil,List.map_cons,List.cons.injEq,
        reduceCtorEq,runs]

theorem Cost.of_path (p : Path s as t) : Cost (runs as) s t :=
  ⟨_,_,p,Equivalent.refl _,Nat.le_refl _⟩

theorem Cost.mono (a : Cost k s t) (le : k ≤ l) : Cost l s t := by
  obtain ⟨bs,u,p,e,h⟩ := a
  exact ⟨_,_,p,e,Nat.le_trans h le⟩

theorem Cost.trans (a : Cost k s t) (b : Cost l t u) : Cost (k+l) s u := by
  obtain ⟨as,v,p,e,h⟩ := a
  obtain ⟨bs,w,q,j,g⟩ := b
  obtain ⟨f,d,hf,sf,rfl⟩ := e.symm
  obtain ⟨cs,r,eq⟩ := q.transport hf d
  have z : Equivalent w (rename f d w) := ⟨f,d,hf,sf,rfl⟩
  exact ⟨_,_,p.append r,z.symm.trans j,Nat.le_trans (runs_append_le ..)
    (Nat.add_le_add h ((runs_eq eq).symm ▸ g))⟩
