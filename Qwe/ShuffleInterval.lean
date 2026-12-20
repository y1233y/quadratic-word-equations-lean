import Qwe.ShuffleMix

/-! Crossing the first gap outside the two initial chains. -/
namespace Qwe.Rauzy.Shuffle

/-- The actual signed path. First it crosses markers, then the final
move crosses a gap which is not a marker. -/
def Interval (M : Marker) (s : State) (as : List Act) (last : Act) (t : State) :=
  ∃ u, Before M s as u ∧ ¬ Across M u last.1 ∧ Move u last t

/-- In either orientation a prefix of the eventual winner's list is
removed. The entire opposing list is consumed before the last step. -/
inductive Plan : Links → Links → List Bool → Bool → Links → Links → Prop where
  | top {p q r d : Links} {bs : List Bool} :
      Mix p q bs d → Plan (p ++ r) q bs false d r
  | bottom {p q r d : Links} {bs : List Bool} :
      Mix p q bs d → Plan p (q ++ r) bs true d r

variable {l : Layout} {p q d r : Links} {b : Bool} {bs : List Bool}
  {M : Marker} {u v t : State} {as : List Act} {a : Act}

theorem Interval.path (h : Interval M u as a t) : Path u (as++[a]) t := by
  obtain ⟨w,i,_,m⟩ := h
  exact i.path.append (.cons m (.nil _))

theorem Plan.length (h : Plan p q bs b d r) :
    bs.length + r.length = p.length + q.length ∧ d.length = bs.length := by
  cases h with
  | top m | bottom m =>
    have z := m.length
    simp only [List.length_append]
    omega

theorem Plan.realize (h : Plan p q bs b d r) (g : Good M l p q)
    (v : Valid (l.start p q)) (ok : Distinct (l.finish b d r)) :
    ∃ as a, Interval M (l.start p q) as a (l.finish b d r) ∧
      as.map Prod.fst = bs ∧ a.1 = b := by
  cases h with
  | @top p q r d bs mix =>
    have z := mix.realize (M := M) (l := l) (e := []) (r := r) (s := [])
      (by simpa using g) (by simpa [Layout.start] using v)
    simp only [List.nil_append,List.append_nil] at z
    obtain ⟨as,h,eq⟩ := z
    have m := finish_top (h.path.valid v) ok
    refine ⟨as,_,⟨_,h,?_,m⟩,eq,rfl⟩
    rintro ⟨x,t,u,mark⟩
    have e : l.y.tail = x := (List.cons.inj u).1
    subst x
    exact g.stopBottom mark
  | @bottom p q r d bs mix =>
    have z := mix.realize (M := M) (l := l) (e := []) (r := []) (s := r)
      (by simpa using g) (by simpa [Layout.start] using v)
    simp only [List.nil_append,List.append_nil] at z
    obtain ⟨as,h,eq⟩ := z
    have m := finish_bottom (h.path.valid v) ok
    refine ⟨as,_,⟨_,h,?_,m⟩,eq,rfl⟩
    rintro ⟨x,t,u,mark⟩
    have e : l.x.tail = x := (List.cons.inj u).1
    subst x
    exact g.stopTop mark

private theorem top_eq (v : Valid (l.read d p [])) (h : Turn (l.read d p []) false t) :
    t = l.finish false d p := by
  have aux {s : State} (m : Turn s false t) : s.1 = t.1 ∧ Win s.1 s.2 t.2 := by
    cases m with
    | top w _ => exact ⟨rfl,w⟩
  obtain ⟨eq,w⟩ := aux h
  exact Prod.ext eq.symm (win_same (v.2.nodup v.1) w (final_win false l.x l.y l.u l.v l.w l.z d p v.1))

private theorem bottom_eq (v : Valid (l.read d [] q)) (h : Turn (l.read d [] q) true t) :
    t = l.finish true d q := by
  have aux {s : State} (m : Turn s true t) : s.2 = t.2 ∧ Win s.2 s.1 t.1 := by
    cases m with
    | bottom w _ => exact ⟨rfl,w⟩
  obtain ⟨eq,w⟩ := aux h
  exact Prod.ext (win_same v.1 w (final_win true l.y l.x l.w l.z l.u l.v d q (v.2.nodup v.1))) eq.symm

theorem Interval.decode (h : Interval M (l.start p q) as a t) (g : Good M l p q)
    (v : Valid (l.start p q)) :
    ∃ d r, Plan p q (as.map Prod.fst) a.1 d r ∧ t = l.finish a.1 d r := by
  obtain ⟨u,k,stop,m⟩ := h
  obtain ⟨i,j,r,s,d,rfl,rfl,mix,rfl,ok⟩ := k.decode g v
  have vu := k.path.valid v
  have turn := m.1
  cases e : a.1 with
  | false =>
    rw [e] at turn stop
    have empty : s = [] := Decidable.byContradiction (fun ne => stop ((bottom_iff ok).mpr ne))
    subst s
    simp only [List.append_nil]
    exact ⟨_,_,.top mix,top_eq vu turn⟩
  | true =>
    rw [e] at turn stop
    have empty : r = [] := Decidable.byContradiction (fun ne => stop ((top_iff ok).mpr ne))
    subst r
    simp only [List.append_nil]
    exact ⟨_,_,.bottom mix,bottom_eq vu turn⟩

theorem Layout.length (l : Layout) (p q : Links) :
    (l.start p q).1.length = p.length + q.length + 2 + l.u.length + l.v.length := by
  have len : (mate false l.y ([] ++ q)).length = q.length + 1 := by
    simpa [own,atoms,names] using (names_mate false l.y [] q).length_eq
  simp only [Layout.start,Layout.read,row,List.length_append,len,own,atoms,List.length_map,
    List.length_cons,List.length_nil]
  omega

theorem Interval.bound (h : Interval M (l.start p q) as a t) (g : Good M l p q)
    (v : Valid (l.start p q)) : (as ++ [a]).length < (l.start p q).1.length := by
  obtain ⟨d,r,plan,_⟩ := h.decode g v
  have bound := plan.length.1
  rw [List.length_map] at bound
  rw [Layout.length,List.length_append,List.length_cons,List.length_nil]
  omega

end Qwe.Rauzy.Shuffle
