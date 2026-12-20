import Qwe.PaperTourTrim

/-! Lemma 16, starting with just the two diagrams and the abstract
quotient in §6.2. The order of letters, their signs, both occurrences,
and the chord matrix are all outputs of the construction. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked

variable {m : Place} {js : List Nat} {F G H : Frame} {l : Tour}
  {n j : Nat} {D : Chords.Diagram n} {name : Fin n → Nat}

theorem principal_on_frame (c : Closed m F.root l) (p : Presents F m l)
    (h : Matchings F) (chart : Chart D name (word l)) (k : Nat → Bool)
    (f : Fin j → Fin n) (inj : ∀ a b, f a = f b → a=b)
    (keep : ∀ e, k (name e) = true ↔ ∃ a, f a = e)
    (g : Matchings H) (q : Quotient m F ((up l).filter (fun i => !(k i))) H) :
    Presents H m (trim k l) ∧ Formula H l.length (D.restrict f inj) := by
  have cl := c.trimmed k
  obtain ⟨_,a,b⟩ := q.unique (trim_quotient c p k) h g cl.matchings
  have view : Presents H m (trim k l) := ⟨by rw [q.root]; exact a,b⟩
  obtain ⟨E,next,matrix⟩ := chart.filter f inj keep
  rw [←word_trim] at next
  have result := rank view (by rw [q.root]; exact cl) next
  have same : E.Kernel = (D.restrict f inj).Kernel := by
    unfold Chords.Diagram.Kernel Chords.Diagram.dot
    rw [matrix]
  unfold Formula Chords.Diagram.Regular at result ⊢
  rw [same,show (trim k l).length = l.length by simp [trim]] at result
  exact ⟨view,result⟩

/-- Restore any subfamily. The quotient deleting the complementary pairs
exists, and every such quotient has the same ordered visits, the same
chord matrix on those indices, and the corresponding rank formula. -/
def Restorations (m : Place) (F : Frame) (l : Tour) (D : Chords.Diagram n)
    (name : Fin n → Nat) : Prop :=
  ∀ {j} (f : Fin j → Fin n) (inj : ∀ a b, f a = f b → a=b),
    ∃ k : Nat → Bool, (∀ e, k (name e) = true ↔ ∃ a, f a = e) ∧
      let rest := (up l).filter (fun i => !(k i))
      (∃ H, Matchings H ∧ Quotient m F rest H) ∧
      ∀ H, Matchings H → Quotient m F rest H →
        Presents H m (trim k l) ∧ Formula H l.length (D.restrict f inj)

/-- The quotient has a single alternating cycle. No display, ordered
walk, expansion, chord chart or rank bound is assumed. -/
theorem quotient_rank (h : Matchings F) (g : Matchings G) (q : Quotient m F js G)
    (one : (classes G).length = 1) :
    ∃ (l : Tour) (D : Chords.Diagram (up l).length),
      G.points.length = 2*l.length ∧ (up l).Perm js ∧
      Closed m F.root l ∧ Presents F m l ∧ Presents G m (bare l) ∧
      Chart D (up l).get (word l) ∧ Formula F l.length D ∧
      Restorations m F l D (up l).get := by
  obtain ⟨l,c,p,u,compact,order⟩ := (q.contracts h g).expand h.reg g one
  obtain ⟨D,chart,full,parts⟩ := circuit_nullity p c
  refine ⟨l,D,order.length_eq.symm.trans (marks_length l),u,c,p,compact,chart,full,?_⟩
  intro j f inj
  obtain ⟨k,keep,cl,_,_⟩ := parts f inj
  exact ⟨k,keep,⟨_,cl.matchings,trim_quotient c p k⟩,
    fun _ => principal_on_frame c p h chart k f inj keep⟩

/-- Equivalent input through a sequence of actual splices. -/
theorem Contracts.rank (h : Matchings F) (g : Matchings G) (q : Contracts m F js G)
    (one : (classes G).length = 1) :
    ∃ (l : Tour) (D : Chords.Diagram (up l).length),
      G.points.length = 2*l.length ∧ (up l).Perm js ∧
      Closed m F.root l ∧ Presents F m l ∧ Presents G m (bare l) ∧
      Chart D (up l).get (word l) ∧ Formula F l.length D ∧
      Restorations m F l D (up l).get :=
  quotient_rank h g (q.quotient g) one

end Qwe.Rauzy.PaperChord.Tour
