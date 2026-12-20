import Qwe.MarkerGraph

/-! Tracking the signed markers of a given path in a component. -/
namespace Qwe.Rauzy.Markers

variable {E F : Graph} {A B C : Lists} {ns : List Nat} {i j n m : Nat}
  {s t u r : State} {a : Act}

def Supported (E : Graph) (ns : List Nat) :=
  ∀ {i e j f}, E i e j f → i ∈ ns ∧ j ∈ ns ∧ i ≠ j

def Sub (E F : Graph) := ∀ {i e j f}, E i e j f → F i e j f

theorem Shift.map (h : Shift E A B) (inc : Sub E F) : Shift F A B := by
  cases h with
  | one edge sign sl => exact .one (inc edge) sign sl

theorem Plan.map (h : Plan E n A B) (inc : Sub E F) : Plan F n A B := by
  induction h with
  | idle => exact .idle
  | step a _ ih => exact .step (a.map inc) ih

theorem Shift.control (h : Shift E A B) (sup : Supported E ns) (nd : ns.Nodup)
    (ok : Clean ns A) : Clean ns B ∧ mass ns A = mass ns B := by
  cases h with
  | @one A x i j e f a b z edge sg sl =>
    obtain ⟨hi,hj,ne⟩ := sup edge
    have d : domain ns A := by
      intro k off
      have diff : k ≠ i := fun eq => off (eq.symm ▸ hi)
      simpa [diff] using ok.1 k off
    have eq := (pop_ids nd hi (at_end e (x,a) (A i))).trans (pop_ids nd hj sl).symm
    exact ⟨⟨d.set hj,eq.nodup ok.2⟩,by simpa [mass,ids] using eq.length_eq⟩

theorem Plan.control (h : Plan E n A B) (sup : Supported E ns) (nd : ns.Nodup)
    (ok : Clean ns A) : Clean ns B ∧ mass ns A = mass ns B := by
  induction h with
  | idle => exact ⟨ok,rfl⟩
  | step one _ ih =>
    obtain ⟨mid,eq⟩ := one.control sup nd ok
    obtain ⟨done,eq'⟩ := ih mid
    exact ⟨done,eq.trans eq'⟩

theorem Shift.passive (h : Shift E A B) (off : ¬Active E i) :
    (A i).Sublist (B i) := by
  cases h with
  | @one A x j k e f a b z edge sg sl =>
    rw [setL_other (show i ≠ j by rintro rfl; exact off ⟨_,_,_,edge⟩)]
    by_cases eq : i = k
    · subst i; rw [setL_same]; exact sl.sub
    · rw [setL_other eq]; exact .refl _

theorem Plan.passive (h : Plan E n A B) (off : ¬Active E i) :
    (A i).Sublist (B i) := by
  induction h with
  | idle => exact .refl _
  | step one _ ih => exact (one.passive off).trans ih

private theorem travel (h : Shift E A B) (i : Nat) (x : Token) (hx : x ∈ A i) :
    ∃ j b, (x.1,b) ∈ B j ∧ Route0 E (i,x.2) (j,b) := by
  cases h with
  | @one A y j k e f a b z edge sg sl =>
    have keep (m : x ∈ A i) : x ∈ setL A k z i := by
      by_cases eq : i = k
      · subst i; rw [setL_same]; exact sl.sub.subset m
      · rwa [setL_other eq]
    by_cases eq : i = j
    · subst j
      rw [setL_same] at hx
      rcases List.mem_cons.mp ((at_end e (y,a) _).perm.mem_iff.mp hx) with rfl|m
      · refine ⟨k,b,?_,.inr ⟨_,.done ⟨e,f,edge,sg⟩⟩⟩
        rw [setL_same]
        exact sl.perm.mem_iff.mpr List.mem_cons_self
      · exact ⟨i,x.2,keep m,.inl rfl⟩
    · rw [setL_other eq] at hx
      exact ⟨i,x.2,keep hx,.inl rfl⟩

theorem Plan.travel (h : Plan E n A B) (i : Nat) (x : Token) (hx : x ∈ A i) :
    ∃ j b, (x.1,b) ∈ B j ∧ Route0 E (i,x.2) (j,b) := by
  induction h generalizing i x with
  | idle => exact ⟨i,x.2,hx,.inl rfl⟩
  | step one _ ih =>
    obtain ⟨k,c,m,p⟩ := Markers.travel one i x hx
    obtain ⟨l,b,mem,q⟩ := ih k _ m
    exact ⟨l,b,mem,p.trans q⟩

theorem Plan.flow (p : Plan E n A B) (net : Network E ns) (nd : ns.Nodup)
    (ok : Clean ns A) : Flow E ns A B := by
  obtain ⟨fin,eq⟩ := p.control net.names nd ok
  refine ⟨ok,fin.1,eq,fun _ off => p.passive off,?_⟩
  intro i act x hx
  obtain ⟨j,b,m,r⟩ := p.travel i x hx
  exact ⟨act,j,b,m,r⟩

theorem Trace.reach (h : Trace s A t B) : Reach s t := by
  induction h with
  | nil => exact .refl _
  | cons m _ _ ih => exact (Reach.one m).trans ih

theorem Trace.plan (h : Trace s A t B) (out : Reach r s) (back : Reach t r) :
    ∃ k, Plan (Edges r) k A B := by
  induction h with
  | nil => exact ⟨0,.idle⟩
  | @cons s t u A B C a m g tail ih =>
    obtain ⟨n,p⟩ := g
    obtain ⟨k,q⟩ := ih (out.trans (.one m)) back
    have inc : Sub (Dart s a) (Edges r) :=
      fun h => ⟨s,a,t,out,m,tail.reach.trans back,h⟩
    exact ⟨_,(p.map inc).trans q⟩

theorem Trace.reduce (h : Trace s A t B) (back : Reach t s) (v : Valid s)
    (d : Distinct s) (clean : Clean (names s.1) A) (many : Multiple (Edges s)) :
    Plan (Edges s) (mass (names s.1) A * fee (names s.1) (mass (names s.1) A)) A B := by
  obtain ⟨n,p⟩ := h.plan (.refl _) back
  have net := network v d many
  exact (p.flow net v.1 clean).solve v.1 net

theorem Clean.perm (h : Clean ns A) {ms : List Nat} (perm : ns.Perm ms) :
    Clean ms A :=
  ⟨fun i hi => h.1 i (fun m => hi (perm.mem_iff.mp m)),
    ((perm.flatMap_right A).map Prod.fst).nodup h.2⟩

theorem mass_perm (A : Lists) {ms : List Nat} (perm : ns.Perm ms) :
    mass ns A = mass ms A := (perm.flatMap_right A).length_eq

theorem Batch.control (h : Batch s a A B) (v : Valid s) (d : Distinct s) :
    Clean (names s.1) A → Clean (names s.1) B ∧ mass (names s.1) A = mass (names s.1) B := by
  obtain ⟨_,p⟩ := h
  exact p.control (fun g => g.inside v d) v.1

theorem Trace.control (h : Trace s A t B) (v : Valid s) (d : Distinct s)
    (ok : Clean (names s.1) A) :
    Clean (names t.1) B ∧ mass (names s.1) A = mass (names t.1) B := by
  induction h with
  | nil => exact ⟨ok,rfl⟩
  | @cons s t u A B C a m g tail ih =>
    obtain ⟨c,e⟩ := g.control v d ok
    obtain ⟨z,f⟩ := ih (m.valid v) m.distinct (c.perm m.1.order.1)
    exact ⟨z,e.trans ((mass_perm B m.1.order.1).trans f)⟩

theorem Shift.drop (h : Shift E A B) (v : Supported E ns)
    (only : ∀ {j}, Active E j → j = i) : (B i).length < (A i).length := by
  cases h with
  | one edge sg sl =>
    have eq := only ⟨_,_,_,edge⟩
    subst i
    rw [setL_other (v edge).2.2,setL_same]
    simp [put]; split <;> simp

theorem Plan.drop (h : Plan E n A B) (v : Supported E ns)
    (only : ∀ {j}, Active E j → j = i) : A = B ∨ (B i).length < (A i).length := by
  induction h with
  | idle => exact .inl rfl
  | step one _ ih =>
    have lt := one.drop v only
    rcases ih with rfl|k
    · exact .inr lt
    · exact .inr (Nat.lt_trans k lt)

end Qwe.Rauzy.Markers
