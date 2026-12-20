import Qwe.ShuffleInterval

/-! Distinct resulting heads are precisely the contracted legality
condition. A negative winner needs a nonempty middle row. -/
namespace Qwe.Rauzy.Shuffle

variable {l : Layout} {d p q r : Links} {M : Marker} {bs : List Bool} {b : Bool}

/-- The middle row lies strictly between the loser chain and the
other occurrence of the winning chain. -/
def Legal (l : Layout) (b : Bool) : Prop :=
  if b then l.y.neg = false ∨ l.u ≠ [] else l.x.neg = false ∨ l.w ≠ []

private theorem first_mem (b : Bool) (p : Links) (x : Handle) (g : Signed.Row) :
    (first (atoms b p) x.tail).name ∈
      names (chain x.neg (atoms (!b) p) x.tail g) := by
  rw [chain_names,names_atoms]
  have start : (first (atoms b p) x.tail).name ∈ p.map Link.name ++ [x.tail.name] := by
    cases p <;> exact List.mem_cons_self ..
  split
  · exact List.mem_reverse.mpr start
  · exact start

private theorem early (b : Bool) (p d : Links) (x y : Handle) (w z : Row)
    (ok : x.neg = false ∨ w ≠ []) :
    ∃ a t, final b x y w z d p = a::t ∧ (first (atoms b p) x.tail).name ∈ names t := by
  have lemma' : ∀ (u v : Row) (g : Signed.Row), u ≠ [] →
      final b x y w z d p = u ++ (chain x.neg (atoms (!b) p) x.tail g ++ v) →
      ∃ a t, final b x y w z d p = a::t ∧ (first (atoms b p) x.tail).name ∈ names t := by
    intro u v g ne eq
    obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil ne
    refine ⟨a,u ++ (chain x.neg (atoms (!b) p) x.tail g ++ v),eq,?_⟩
    simp only [names,List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ (first_mem b p x g))
  cases sign : x.neg with
  | false =>
    apply lemma' (w ++ chain false (atoms (!b) d) y.tail y.tail.gap) z x.opposite
    · simp [chain]
    · simp [final,result,sign]
  | true =>
    apply lemma' w (chain true (atoms (!b) d) y.tail x.opposite ++ z) (Signed.bar y.tail.gap)
    · simpa [sign] using ok
    · simp [final,result,sign]

private theorem first_row (b : Bool) (x y : Handle) (u v : Row) (d p : Links) :
    ∃ t, row b x y u v d p [] = first (atoms b p) x.tail :: t := by
  cases p <;> exact ⟨_,rfl⟩

private theorem distinct_end (b : Bool) (x y : Handle) (u v w z : Row) (d p : Links)
    (ok : x.neg = false ∨ w ≠ []) (nd : (names (final b x y w z d p)).Nodup) :
    Distinct (row b x y u v d p [],final b x y w z d p) := by
  obtain ⟨a,t,e,m⟩ := early b p d x y w z ok
  rw [e] at nd ⊢
  obtain ⟨r,h⟩ := first_row b x y u v d p
  rw [h]
  exact ⟨_,_,_,_,rfl,rfl,fun he => (List.nodup_cons.mp nd).1 (he ▸ m)⟩

theorem top_legal (v : Valid (l.read d p [])) (ok : Legal l false) :
    Distinct (l.finish false d p) := by
  have f := final_win false l.x l.y l.u l.v l.w l.z d p v.1
  exact distinct_end false l.x l.y l.u l.v l.w l.z d p ok (f.order.nodup (v.2.nodup v.1))

theorem bottom_legal (v : Valid (l.read d [] q)) (ok : Legal l true) :
    Distinct (l.finish true d q) := by
  have f := final_win true l.y l.x l.w l.z l.u l.v d q (v.2.nodup v.1)
  obtain ⟨i,j,u,w,hi,hj,ne⟩ :=
    distinct_end true l.y l.x l.w l.z l.u l.v d q ok (f.order.nodup v.1)
  exact ⟨j,i,w,u,hj,hi,ne.symm⟩

theorem Mix.path (mix : Mix p q bs d) {e s : Links}
    (v : Valid (l.read e (p++r) (q++s))) :
    ∃ as, Path (l.read e (p++r) (q++s)) as (l.read (e++d) r s) ∧
      as.map Prod.fst = bs := by
  induction mix generalizing e with
  | nil => simp; exact .nil _
  | top _ ih =>
    have m := from_top v
    obtain ⟨as,t,eq⟩ := ih (m.valid v)
    simp only [List.append_assoc,List.singleton_append] at t
    exact ⟨_,.cons m t,congrArg (List.cons _) eq⟩
  | bottom _ ih =>
    have m := from_bottom v
    obtain ⟨as,t,eq⟩ := ih (m.valid v)
    simp only [List.append_assoc,List.singleton_append] at t
    exact ⟨_,.cons m t,congrArg (List.cons _) eq⟩

theorem Plan.path (h : Plan p q bs b d r) (v : Valid (l.start p q)) (ok : Legal l b) :
    ∃ as, Path (l.start p q) as (l.finish b d r) ∧ as.map Prod.fst = bs ++ [b] := by
  cases h with
  | @top p q r d bs mix =>
    have z := mix.path (l := l) (e := []) (r := r) (s := [])
      (by simpa [Layout.start] using v)
    simp only [List.nil_append,List.append_nil] at z
    obtain ⟨as,h,eq⟩ := z
    have m := finish_top (h.valid v) (top_legal (h.valid v) ok)
    exact ⟨_,h.append (.cons m (.nil _)),by rw [List.map_append,eq]; rfl⟩
  | @bottom p q r d bs mix =>
    have z := mix.path (l := l) (e := []) (r := []) (s := r)
      (by simpa [Layout.start] using v)
    simp only [List.nil_append,List.append_nil] at z
    obtain ⟨as,h,eq⟩ := z
    have m := finish_bottom (h.valid v) (bottom_legal (h.valid v) ok)
    exact ⟨_,h.append (.cons m (.nil _)),by rw [List.map_append,eq]; rfl⟩

theorem plan_path (h : Plan p q bs b d r) (v : Valid (l.start p q)) (ok : Legal l b) :
    ∃ as, Path (l.start p q) as (l.finish b d r) ∧ as.map Prod.fst = bs ++ [b] ∧
      as.length < (l.start p q).1.length := by
  obtain ⟨as,pth,eq⟩ := h.path v ok
  have bound := h.length
  have len := congrArg List.length eq
  simp at len
  exact ⟨_,pth,eq,by rw [Layout.length]; omega⟩

end Qwe.Rauzy.Shuffle
