import Qwe.PaperChordDirection

/-! §8.4. The open interval between the visits of a noncrossing chord
contains either both visits of every other chord or neither. Compute
the positions in the actual traversal word to read this interval in
the two rows. -/
namespace Qwe.Rauzy.PaperChord.Innermost
open Select
variable {n : Nat} {D : Chords.Diagram n} {w : Row} {label : Fin n → Nat}

def insideArc (x y p : Nat) := (x < p ∧ p < y) ∨ (y < p ∧ p < x)

/-- If just one visit were inside, the four visits would alternate. -/
theorem both_visits {u v : Fin n} (ne : u ≠ v) (no : ¬ D.H u v = true)
    {a b x y : Nat} (ha : D.hits u a) (hb : D.hits u b) (ab : a ≠ b)
    (hx : D.hits v x) (hy : D.hits v y) :
    insideArc a b x ↔ insideArc a b y := by
  have lo := D.disjoint u v ne (D.lo u) (.inl rfl)
  have hi := D.disjoint u v ne (D.hi u) (.inr rfl)
  have := D.ordered u
  have := D.ordered v
  rw [D.alternating ne] at no
  unfold Chords.Diagram.hits at ha hb hx hy
  unfold insideArc
  omega

private theorem pos {l p q : List Nat} {z : Nat} (nd : l.Nodup)
    (split : l = p ++ z :: q) : l.idxOf z = p.length := by
  subst l
  have miss : z ∉ p := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  simp [List.idxOf_append,miss]

private theorem found (chart : Chart D label w) {u : Fin n} {p q : List Nat}
    (eq : names w = p ++ label u :: q) : D.hits u p.length := by
  have h : (names w)[p.length]? = some (label u) := by
    rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [names,List.getElem?_map] at h
  obtain ⟨x,m,hx⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i,e,a⟩ := chart.occ m
  rwa [←chart.uniq i u (e.trans hx)]

/-- Row positions and positions in R,V,T,W⁻¹,S⁻¹,U⁻¹. The six
successive lengths below are r,v,t,w,s,u. -/
def Upper (r v t w s u i j a x : Nat) :=
  (a < i ∧ r+v+t+w+s ≤ x ∧ x+a = r+v+t+w+s+u) ∨
  (i < a ∧ a < j ∧ r ≤ x ∧ x < r+v ∧ x+i+1 = r+a) ∨
  (j < a ∧ r+v+t ≤ x ∧ x < r+v+t+w ∧ x+a = r+v+t+w+j)

def Lower (r v t w s i j a x : Nat) :=
  (a < i ∧ x < r ∧ x+1 = a) ∨
  (i < a ∧ a < j ∧ r+v+t+w ≤ x ∧ x < r+v+t+w+s ∧ x+a = r+v+t+w+s+i) ∨
  (j < a ∧ r+v ≤ x ∧ x < r+v+t ∧ x+j+1 = r+v+a)

private theorem word_names (P : Board) :
    names P.word = names P.R ++ (names P.V ++ (names P.T ++ ((names P.W).reverse ++
      ((names P.S).reverse ++ (names P.U).reverse)))) := by
  simp [Board.word,names,backward,List.map_map,Function.comp_def,turn]

private theorem row_names (P : Board) :
    names P.state.1 = P.A.name :: (names P.U ++ P.B.name ::
      (names P.V ++ P.C.name :: (names P.W ++ [P.D.name]))) ∧
    names P.state.2 = P.D.name :: (names P.R ++ P.B.name ::
      (names P.S ++ P.C.name :: (names P.T ++ [P.A.name]))) := by
  simp [Board.state,names]

variable (P : Board) {E : Chords.Diagram P.extra.length}
set_option maxHeartbeats 800000 in
theorem upper_position (v : Valid P.state) (chart : Chart E P.extra.get P.word)
    (e : Fin P.extra.length) :
    ∃ x, E.hits e x ∧ Upper (names P.R).length (names P.V).length (names P.T).length
      (names P.W).length (names P.S).length (names P.U).length (U P.state P.B.name)
      (U P.state P.C.name) (U P.state (P.extra.get e)) x := by
  have a := (row_names P).1
  have l : U P.state P.B.name = (P.A.name :: names P.U).length :=
    pos (q := names P.V ++ P.C.name :: (names P.W ++ [P.D.name])) v.1 a
  have h : U P.state P.C.name =
      (P.A.name :: (names P.U ++ P.B.name :: names P.V)).length :=
    pos (q := names P.W ++ [P.D.name]) v.1 (by simp [a])
  have m := P.extra.get_mem e
  change P.extra.get e ∈ names P.U ++ names P.V ++ names P.W at m
  simp only [List.mem_append] at m
  rcases m with (m|m)|m <;> obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp m
  · have b : U P.state (P.extra.get e) = (P.A.name :: p).length :=
      pos (q := q ++ P.B.name :: (names P.V ++ P.C.name :: (names P.W ++ [P.D.name])))
        v.1 (by simp [a,eq])
    have hit := found chart (u := e)
      (p := names P.R ++ names P.V ++ names P.T ++ (names P.W).reverse ++
        (names P.S).reverse ++ q.reverse) (q := p.reverse) (by simp [word_names,eq])
    refine ⟨_,hit,.inl ?_⟩
    rw [b,l]
    simp [eq] <;> omega
  · have b : U P.state (P.extra.get e) = (P.A.name :: (names P.U ++ P.B.name :: p)).length :=
      pos (q := q ++ P.C.name :: (names P.W ++ [P.D.name])) v.1 (by simp [a,eq])
    have hit := found chart (u := e) (p := names P.R ++ p)
      (q := q ++ names P.T ++ (names P.W).reverse ++ (names P.S).reverse ++ (names P.U).reverse)
      (by simp [word_names,eq])
    refine ⟨_,hit,.inr (.inl ?_)⟩
    rw [b,l,h]
    simp [eq] <;> omega
  · have b : U P.state (P.extra.get e) =
        (P.A.name :: (names P.U ++ P.B.name :: (names P.V ++ P.C.name :: p))).length :=
      pos (q := q ++ [P.D.name]) v.1 (by simp [a,eq])
    have hit := found chart (u := e) (p := names P.R ++ names P.V ++ names P.T ++ q.reverse)
      (q := p.reverse ++ (names P.S).reverse ++ (names P.U).reverse) (by simp [word_names,eq])
    refine ⟨_,hit,.inr (.inr ?_)⟩
    rw [b,h]
    simp [eq] <;> omega

set_option maxHeartbeats 800000 in
theorem lower_position (v : Valid P.state) (chart : Chart E P.extra.get P.word)
    (e : Fin P.extra.length) :
    ∃ y, E.hits e y ∧ Lower (names P.R).length (names P.V).length (names P.T).length
      (names P.W).length (names P.S).length (V P.state P.B.name)
      (V P.state P.C.name) (V P.state (P.extra.get e)) y := by
  have nd := v.2.nodup v.1
  have a := (row_names P).2
  have l : V P.state P.B.name = (P.D.name :: names P.R).length :=
    pos (q := names P.S ++ P.C.name :: (names P.T ++ [P.A.name])) nd a
  have h : V P.state P.C.name =
      (P.D.name :: (names P.R ++ P.B.name :: names P.S)).length :=
    pos (q := names P.T ++ [P.A.name]) nd (by simp [a])
  have m := (P.partition v).2.2.2.mem_iff.mp (P.extra.get_mem e)
  simp only [Board.lower,List.mem_append] at m
  rcases m with (m|m)|m <;> obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp m
  · have b : V P.state (P.extra.get e) = (P.D.name :: p).length :=
      pos (q := q ++ P.B.name :: (names P.S ++ P.C.name :: (names P.T ++ [P.A.name])))
        nd (by simp [a,eq])
    have hit := found chart (u := e) (p := p)
      (q := q ++ names P.V ++ names P.T ++ (names P.W).reverse ++ (names P.S).reverse ++
        (names P.U).reverse) (by simp [word_names,eq])
    refine ⟨_,hit,.inl ?_⟩
    rw [b,l]
    simp [eq] <;> omega
  · have b : V P.state (P.extra.get e) = (P.D.name :: (names P.R ++ P.B.name :: p)).length :=
      pos (q := q ++ P.C.name :: (names P.T ++ [P.A.name])) nd (by simp [a,eq])
    have hit := found chart (u := e)
      (p := names P.R ++ names P.V ++ names P.T ++ (names P.W).reverse ++ q.reverse)
      (q := p.reverse ++ (names P.U).reverse) (by simp [word_names,eq])
    refine ⟨_,hit,.inr (.inl ?_)⟩
    rw [b,l,h]
    simp [eq] <;> omega
  · have b : V P.state (P.extra.get e) =
        (P.D.name :: (names P.R ++ P.B.name :: (names P.S ++ P.C.name :: p))).length :=
      pos (q := q ++ [P.A.name]) nd (by simp [a,eq])
    have hit := found chart (u := e) (p := names P.R ++ names P.V ++ p)
      (q := q ++ (names P.W).reverse ++ (names P.S).reverse ++ (names P.U).reverse)
      (by simp [word_names,eq])
    refine ⟨_,hit,.inr (.inr ?_)⟩
    rw [b,h]
    simp [eq] <;> omega

variable {r v t w' s u i j i' j' k k' z a b x : Nat}

private theorem visits_distinct (p : Upper r v t w' s u i j k a)
    (q : Lower r v t w' s i' j' k' b) : a ≠ b := by
  unfold Upper at p
  unfold Lower at q
  omega

def consecutive (i j i' j' k k' l m : Nat) :=
  i < j ∧ i' < j' ∧ ( ((k < i ∧ i' < k' ∧ k' < j') ∨ (i < k ∧ k < j ∧ k' < i')) ∧ l = i ∧ m = i' ∨
  ((j < k ∧ i' < k' ∧ k' < j') ∨ (i < k ∧ k < j ∧ j' < k')) ∧ l = j ∧ m = j')

set_option maxHeartbeats 1000000 in
private theorem upper_arc {l m : Nat} (p : Upper r v t w' s u i j k a)
    (q : Lower r v t w' s i' j' k' b)
    (side : consecutive i j i' j' k k' l m) (h : Upper r v t w' s u i j z x) :
    insideArc a b x ↔ insideArc l k z := by
  unfold Upper at p h
  unfold Lower at q
  unfold consecutive at side
  unfold insideArc
  rcases side with ⟨_,_,⟨g|g,rfl,rfl⟩|⟨g|g,rfl,rfl⟩⟩ <;> omega

set_option maxHeartbeats 1000000 in
private theorem lower_arc {l m : Nat} (p : Upper r v t w' s u i j k a)
    (q : Lower r v t w' s i' j' k' b)
    (side : consecutive i j i' j' k k' l m) (h : Lower r v t w' s i' j' z x) :
    insideArc a b x ↔ insideArc m k' z := by
  unfold Upper at p
  unfold Lower at q h
  unfold consecutive at side
  unfold insideArc
  rcases side with ⟨_,_,⟨g|g,rfl,rfl⟩|⟨g|g,rfl,rfl⟩⟩ <;> omega

theorem no_cross_interval (valid : Valid P.state) (chart : Chart E P.extra.get P.word)
    (f g : Fin P.extra.length) (ne : f ≠ g) (no : ¬ E.H f g = true)
    {l m : Nat} (side : consecutive (U P.state P.B.name) (U P.state P.C.name)
      (V P.state P.B.name) (V P.state P.C.name)
      (U P.state (P.extra.get f)) (V P.state (P.extra.get f)) l m) :
    insideArc l (U P.state (P.extra.get f)) (U P.state (P.extra.get g)) ↔
    insideArc m (V P.state (P.extra.get f)) (V P.state (P.extra.get g)) := by
  obtain ⟨_,a,p⟩ := upper_position P valid chart f
  obtain ⟨_,b,q⟩ := lower_position P valid chart f
  obtain ⟨_,x,h⟩ := upper_position P valid chart g
  obtain ⟨_,y,j⟩ := lower_position P valid chart g
  exact (upper_arc p q side h).symm.trans
    ((both_visits ne no a b (visits_distinct p q) x y).trans (lower_arc p q side j))

end Qwe.Rauzy.PaperChord.Innermost
