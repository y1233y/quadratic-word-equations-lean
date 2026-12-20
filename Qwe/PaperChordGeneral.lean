import Qwe.PaperChordCircuit

/-! §6.3. The rank and nullity formulas for every positive k and
every subset of the deleted pairs. The input is the expanded tour
of the contracted cycle. Both matchings of a partial restoration
are constructed by skipping the omitted visits along its paths. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked

variable {F : Frame} {m : Place} {x : Point} {l : Tour}
  {n j : Nat} {D : Chords.Diagram n} {name : Fin n → Nat}

theorem card (h : Closed m x l) (chart : Chart D name (word l)) : (up l).length = n := by
  have nd := pins_nd (List.nodup_append.mp h.distinct).2.1
  have nd' : ((List.finRange n).map name).Nodup :=
    List.Pairwise.map _ (fun i j ne e => ne (chart.uniq i j e)) (List.nodup_finRange _)
  have perm : (up l).Perm ((List.finRange n).map name) := by
    apply (List.perm_ext_iff_of_nodup nd nd').mpr
    intro i
    rw [←h.mem,List.mem_map]
    constructor
    · intro a
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp a
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp mt
      have hit : (word l)[k.val]? = some t := List.getElem?_eq_some_iff.mpr ⟨k.isLt,hk⟩
      obtain ⟨e,eq,_⟩ := chart.occ hit
      exact ⟨_,List.mem_finRange _,eq⟩
    · rintro ⟨e,_,rfl⟩
      obtain ⟨t,_,p,_,eq,_⟩ := chart.ends e
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? p,eq⟩
  simpa using perm.length_eq

def Formula (F : Frame) (k : Nat) (D : Chords.Diagram n) :=
  F.points.length = 2*(k+n) ∧ (D.Regular ↔ (classes F).length = 1) ∧
  ∃ d, Chords.Exactly D.Kernel (2^d) ∧ d ≤ n ∧ (classes F).length = d+1 ∧
    (n-d) + (k-1) = F.points.length/2 - (classes F).length

theorem rank (r : Presents F m l) (h : Closed m F.root l) (chart : Chart D name (word l)) :
    Formula F l.length D := by
  have sz : F.points.length = 2*(l.length+n) := by
    rw [(presents_points r h).length_eq,List.length_append,marks_length,pins_length,
      card h chart,Nat.mul_add]
  have col := colors r h chart
  refine ⟨sz,D.regular_iff_one col,?_⟩
  rw [sz,show 2*(l.length+n)/2 = l.length+n by omega]
  exact D.rank_formula col (List.length_pos_iff.mpr h.nonempty)

/-- A tour of the display chosen for a state gives its actual μ,
without using any rank formula for an inversion matrix. -/
theorem state_rank {s : State} (r : Presents (frame s) m l)
    (h : Closed m (frame s).root l) (chart : Chart D name (word l)) :
    ∃ d, Chords.Exactly D.Kernel (2^d) ∧ d ≤ n ∧ cycles s = d+1 ∧
      (n-d) + (l.length-1) = mu s := (rank r h chart).2.2

def trim (k : Nat → Bool) (l : Tour) :=
  l.map fun a => { a with upper := a.upper.filter (survive k), lower := a.lower.filter (survive k) }

theorem word_trim (k : Nat → Bool) (l : Tour) :
    word (trim k l) = (word l).filter (survive k) := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [trim,word] at ih ⊢; exact ih

private theorem pin_subset (m : Place) (k : Nat → Bool) (ns : List Nat) :
    (pins m (ns.filter k)).Sublist (pins m ns) := by
  induction ns with
  | nil => exact .refl _
  | cons i ns ih =>
    cases p : k i
    · rw [List.filter_cons_of_neg (by simp [p])]
      exact .cons _ (.cons _ ih)
    · rw [List.filter_cons_of_pos p]
      exact .cons_cons _ (.cons_cons _ ih)

theorem Closed.trimmed (h : Closed m x l) (k : Nat → Bool) : Closed m x (trim k l) := by
  have a (l : Tour) : marks (trim k l) = marks l ∧
      up (trim k l) = (up l).filter k ∧ down (trim k l) = (down l).filter k ∧
      ∀ y, finish y (trim k l) = finish y l := by
    induction l with
    | nil => simp [trim,marks,up,down,finish]
    | cons g l ih =>
      obtain ⟨a,b,c,d⟩ := ih
      simp [trim,marks,up,down,finish,names,List.filter_map,Function.comp_def] at *
      exact ⟨a,congrArg (fun t => _ ++ t) b,congrArg (fun t => _ ++ t) c,d g.stop⟩
  obtain ⟨ma,u,d,f⟩ := a l
  refine ⟨by simp [trim,h.nonempty],(f _).trans h.cycle,?_,?_⟩
  · rw [u,d]; exact h.matching.filter _
  · rw [ma,u]; exact h.distinct.sublist ((pin_subset m k _).append_left _)

/-- Every choice of indices determines its own concrete restored
frame; the names of the other visits are simply filtered away. -/
theorem principal (h : Closed m x l) (chart : Chart D name (word l))
    (f : Fin j → Fin n) (inj : ∀ a b, f a = f b → a=b) :
    ∃ k : Nat → Bool, (∀ e, k (name e) = true ↔ ∃ a, f a = e) ∧
      Closed m x (trim k l) ∧ Regular (diagram m x (trim k l)) ∧
      Formula (diagram m x (trim k l)) l.length (D.restrict f inj) := by
  classical
  let k (i : Nat) := decide (∃ a, name (f a) = i)
  have keep (e : Fin n) : k (name e) = true ↔ ∃ a, f a = e := by
    simp only [k,decide_eq_true_eq]
    exact ⟨fun ⟨a,g⟩ => ⟨a,chart.uniq _ _ g⟩,fun ⟨a,g⟩ => ⟨a,congrArg name g⟩⟩
  have closed := h.trimmed k
  refine ⟨k,keep,closed,closed.regular,?_⟩
  obtain ⟨E,next,matrix⟩ := chart.filter f inj keep
  rw [←word_trim] at next
  have result := rank (presents x m (trim k l)) closed next
  have same : E.Kernel = (D.restrict f inj).Kernel := by
    unfold Chords.Diagram.Kernel Chords.Diagram.dot
    rw [matrix]
  unfold Formula Chords.Diagram.Regular at result ⊢
  rw [same,show (trim k l).length = l.length by simp [trim]] at result
  exact result

/-- Full statement with the chord matrix constructed from the visits. -/
theorem circuit_nullity (r : Presents F m l) (h : Closed m F.root l) :
    ∃ D : Chords.Diagram (up l).length, Chart D (up l).get (word l) ∧
      Formula F l.length D ∧
      ∀ {j} (f : Fin j → Fin (up l).length) (inj : ∀ a b, f a = f b → a=b),
        ∃ k : Nat → Bool, (∀ e, k ((up l).get e) = true ↔ ∃ a, f a = e) ∧
          Closed m F.root (trim k l) ∧ Regular (diagram m F.root (trim k l)) ∧
          Formula (diagram m F.root (trim k l)) l.length (D.restrict f inj) := by
  obtain ⟨D,chart⟩ := h.index
  exact ⟨D,chart,rank r h chart,fun _ _ => principal h chart _ _⟩

end Qwe.Rauzy.PaperChord.Tour
