import Qwe.Decode
import Qwe.Reverse
import Qwe.MatchList

/-! Pair the two readings by uniqueness of labelled paths up to reversal.
A reversed slot contributes the reversed word with all signs changed. -/
namespace Qwe.Dual

variable {g : Val} {w : Spell} {r : Rows} {cs : List CTag} {xs : List Nat}
    {bs : Selections}

def Compatible (w : Spell) (a y : Reading) : Prop :=
  a.l = y.l ∧ a.r = y.r ∧
  Signed.expand (assign w) a.row = Signed.expand (assign w) y.row

private theorem eval_reading (g : Val) (b : Bool) (w : Spell) (a : Reading) :
    Signed.expand (assign w) a.row = dropIndices (traceReading g b w a).word :=
  realize_line _ _ _ _

theorem choose_orientation (a y : Reading)
    (same : traceReading g false w a = traceReading g true w y ∨
      traceReading g false w a = (traceReading g true w y).rev) :
    ∃ z : Reading, Compatible w a z ∧ z.faces.Perm y.faces ∧
      z.names.Perm y.names ∧ z.ends.Perm y.ends := by
  rcases same with h | h
  · refine ⟨y,⟨congrArg Strand.left h,congrArg Strand.right h,?_⟩,.rfl,.rfl,.rfl⟩
    rw [eval_reading g false,eval_reading g true w y,h]
  · refine ⟨y.rev,⟨congrArg Strand.left h,congrArg Strand.right h,?_⟩,
      y.faces_rev,y.names_rev,List.Perm.swap ..⟩
    rw [Reading.expand_rev,eval_reading g false,eval_reading g true w y,h]
    exact drop_rev _


private theorem orient_all (qs : List (PathWord × PathWord)) (u v : List Reading)
    (left : u.map (traceReading g false w) = qs.map Prod.fst)
    (right : v.map (traceReading g true w) = qs.map Prod.snd)
    (same : ∀ a ∈ qs, a.1 = a.2 ∨ a.1 = Strand.rev a.2) :
    ∃ p : Paired, side false p = u ∧
      ((side true p).flatMap Reading.faces).Perm (v.flatMap Reading.faces) ∧
      ((side true p).flatMap Reading.names).Perm (v.flatMap Reading.names) ∧
      ((side true p).flatMap Reading.ends).Perm (v.flatMap Reading.ends) ∧
      ∀ a ∈ p, Compatible w a.1 a.2 := by
  induction qs generalizing u v with
  | nil =>
    simp at left right; subst u; subst v; exact ⟨[],rfl,.rfl,.rfl,.rfl,by simp⟩
  | cons d qs ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      cases v with
      | nil => contradiction
      | cons y v =>
        obtain ⟨la,ls⟩ := List.cons.inj left
        obtain ⟨ry,rs⟩ := List.cons.inj right
        obtain ⟨p,hp,f,n,e,c⟩ := ih u v ls rs (fun i hi => same i (by simp [hi]))
        obtain ⟨z,cz,fz,nz,ez⟩ := choose_orientation (g := g) (w := w) a y
          (by rw [la,ry]; exact same d (by simp))
        refine ⟨(a,z)::p,congrArg (List.cons a) hp,fz.append f,nz.append n,ez.append e,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | m
        · exact cz
        · exact c i m


/-- Both projected matchings cover the *same* incidence list of
letters. Orient the second list of paths to agree with the first. -/
theorem paired_readings {u v : List Reading}
    (parts : Decomposition g r xs bs w)
    (nd : (ports (matchRows (lr g) r)).Nodup)
    {letter : CTag → Nat} {decode : Nat → Nat}
    (restore : ∀ c ∈ cs, decode (letter c) = c.1)
    (d : Readout g false w r cs xs bs u letter)
    (e : Readout g true w r cs xs bs v letter) :
    ∃ p, Layout r cs xs bs p ∧ Signed.Solves (assign w) (equations p) := by
  obtain ⟨qs,pl,pr,cmp⟩ := unique_strands (d.matchesEdges.trans e.matchesEdges.symm)
    (d.matchesEdges.ports.nodup_iff.mpr nd)
  obtain ⟨l,ul,eq⟩ := alignList _ pl.symm
  obtain ⟨k,vk,eq'⟩ := alignList _ pr.symm
  obtain ⟨p,p1,f,n,a,ok⟩ := orient_all qs l k eq eq' cmp
  refine ⟨p,⟨parts.exactJ,parts.uniq,?_,?_,?_,?_⟩,?_⟩
  · refine ⟨letter,decode,restore,?_⟩
    intro q m
    have h := ok q m
    have left : q.1 ∈ side false p := List.mem_map.mpr ⟨q,m,rfl⟩
    rw [p1] at left
    exact ⟨h.1,h.2.1,d.colors _ (ul.mem_iff.mpr left)⟩
  · intro b; cases b
    · rw [p1]; exact (ul.symm.flatMap_right _).trans d.ends
    · exact (a.trans (vk.symm.flatMap_right _)).trans e.ends
  · intro b; cases b
    · rw [p1]; exact (ul.symm.flatMap_right _).trans d.names
    · exact (n.trans (vk.symm.flatMap_right _)).trans e.names
  · intro b; cases b
    · rw [p1]; exact (ul.symm.flatMap_right _).trans d.faces
    · exact (f.trans (vk.symm.flatMap_right _)).trans e.faces
  · intro t m
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp m
    exact (ok q qm).2.2

theorem build_layout (ok : soundRows g r) (mk : (marks r).Perm (collection cs xs))
    (nc : cs.Nodup) (nx : xs.Nodup)
    (ha : ∀ e ∈ forget r, (∀ a ∈ Anchors.row g e.1, Anchors.Anchored (forget r) g a) ∧
      (∀ a ∈ Anchors.row g e.2, Anchors.Anchored (forget r) g a)) :
    ∃ bs p z, Layout r cs xs bs p ∧ Signed.Solves z (equations p) := by
  obtain ⟨root,col⟩ := letters_spec ok ha
  obtain ⟨lab,decode,fresh⟩ := Fresh.relabel col
  have restore (c : CTag) (m : c ∈ cs) : decode (lab (.inl c)) = c.1 :=
    fresh.original _ ((letter_inc mk ok).mem_iff.mpr
      (List.mem_append.mpr (.inl (List.mem_map_of_mem m))))
  obtain ⟨bs,w,cut⟩ := cut_paths ok mk nx root
  obtain ⟨u,readL⟩ := read_side ok mk nx root fresh cut false
  obtain ⟨v,readR⟩ := read_side ok mk nx root fresh cut true
  have nd := (letter_inc mk ok).nodup_iff.mpr (collection_nd nc (dots_nd xs (len g) nx))
  obtain ⟨p,ly,sat⟩ := paired_readings cut nd (letter := fun c => lab (.inl c)) restore readL readR
  exact ⟨bs,p,assign w,ly,sat⟩

end Qwe.Dual
