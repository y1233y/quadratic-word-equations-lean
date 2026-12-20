import Qwe.PaperChordBuild
/-! Deleting visits of omitted pairs is order preserving on the
remaining visits. The entire chord matrix therefore restricts to
the corresponding principal submatrix, with its given labeling. -/
namespace Qwe.Rauzy.PaperChord
variable {w : Row} {x : Cell} {k : Nat → Bool} {i j m n : Nat}

def survive (k : Nat → Bool) (x : Cell) := k x.name
def slot (w : Row) (k : Nat → Bool) (i : Nat) :=
  ((w.take i).filter (survive k)).length

private theorem retained (hit : w[i]? = some x) (keep : k x.name = true) :
    (w.filter (survive k))[slot w k i]? = some x := by
  induction w generalizing i with
  | nil => simp at hit
  | cons y w ih =>
    cases i with
    | zero =>
      obtain rfl : y = x := by simpa using hit
      simp [slot,survive,keep]
    | succ i =>
      have g := ih (i := i) (by simpa using hit)
      unfold slot at g ⊢
      cases e : survive k y <;> simp [e,g]

private theorem prior (hit : w[i]? = some x) (keep : k x.name = true) (lt : i < j) :
    slot w k i < slot w k j := by
  obtain ⟨l,e⟩ : ∃ l, j = i+1+l := ⟨j-(i+1),by omega⟩
  obtain ⟨vi,h⟩ := List.getElem?_eq_some_iff.mp hit
  have ok : survive k x = true := keep
  rw [slot,slot,e,List.take_add,List.take_succ_eq_append_getElem vi,h]
  simp [ok]

private theorem recover_hit (e : (w.filter (survive k))[i]? = some x) :
    ∃ j, w[j]? = some x ∧ k x.name = true ∧ slot w k j = i := by
  induction w generalizing i with
  | nil => simp at e
  | cons y w ih =>
    cases h : survive k y with
    | false =>
      simp [h] at e
      obtain ⟨j,t,p,q⟩ := ih e
      exact ⟨j+1,by simpa using t,p,by simpa [slot,h] using q⟩
    | true =>
      cases i with
      | zero =>
        obtain rfl : y=x := by simpa [h] using e
        exact ⟨0,rfl,h,rfl⟩
      | succ i =>
        obtain ⟨j,t,p,q⟩ := ih (i := i) (by simpa [h] using e)
        exact ⟨j+1,by simpa using t,p,by simpa [slot,h] using q⟩

namespace Chart
variable {D : Chords.Diagram n} {name : Fin n → Nat}
    (chart : Chart D name w) (f : Fin m → Fin n)
    (inj : ∀ e g, f e = f g → e=g)
    (keep : ∀ e, k (name e) = true ↔ ∃ a, f a=e)
include chart inj keep

theorem filter :
    ∃ E : Chords.Diagram m, Chart E (name ∘ f) (w.filter (survive k)) ∧
      E.H = (D.restrict f inj).H := by
  have live (a : Fin m) : k (name (f a)) = true := (keep _).mpr ⟨a,rfl⟩
  have at_end (a : Fin m) (i : Nat) (h : D.hits (f a) i) :
      ∃ x, w[i]? = some x ∧ k x.name = true := by
    obtain ⟨x,y,s,t,u,v,_⟩ := chart.ends (f a)
    rcases h with rfl|rfl
    · exact ⟨x,s,u.symm ▸ live a⟩
    · exact ⟨y,t,v.symm ▸ live a⟩
  have lt {a b : Fin m} {i j : Nat} (x : D.hits (f a) i) (y : D.hits (f b) j) :
      slot w k i < slot w k j ↔ i < j := by
    obtain ⟨_,u,p⟩ := at_end _ _ x
    obtain ⟨_,v,q⟩ := at_end _ _ y
    refine ⟨fun h => Nat.lt_of_not_ge (fun e => ?_),prior u p⟩
    rcases Nat.eq_or_lt_of_le e with rfl|e
    · exact Nat.lt_irrefl _ h
    · exact Nat.lt_asymm h (prior v q e)
  have order (a : Fin m) : slot w k (D.lo (f a)) < slot w k (D.hi (f a)) :=
    (lt (a := a) (b := a) (.inl rfl) (.inr rfl)).mpr (D.ordered _)
  have disj (a b : Fin m) (ne : a ≠ b) (i : Nat)
      (x : i = slot w k (D.lo (f a)) ∨ i = slot w k (D.hi (f a))) :
      ¬(i = slot w k (D.lo (f b)) ∨ i = slot w k (D.hi (f b))) := by
    have entry (a : Fin m) (h : i = slot w k (D.lo (f a)) ∨ i = slot w k (D.hi (f a))) :
        (names (w.filter (survive k)))[i]? = some (name (f a)) := by
      obtain ⟨x,y,s,t,u,v,_⟩ := chart.ends (f a)
      rcases h with rfl|rfl
      · exact (at_name (retained s (u.symm ▸ live a))).trans (congrArg some u)
      · exact (at_name (retained t (v.symm ▸ live a))).trans (congrArg some v)
    intro y
    exact ne (inj a b (chart.uniq _ _ (Option.some.inj ((entry a x).symm.trans (entry b y)))))
  let E : Chords.Diagram m :=
    ⟨fun a => slot w k (D.lo (f a)),fun a => slot w k (D.hi (f a)),
      fun a => D.same (f a),order,disj⟩
  refine ⟨E,⟨fun a b h => inj a b (chart.uniq _ _ h),?_,?_⟩,?_⟩
  · intro a
    obtain ⟨x,y,s,t,u,v,b⟩ := chart.ends (f a)
    exact ⟨x,y,retained s (u.symm ▸ live a),retained t (v.symm ▸ live a),u,v,b⟩
  · intro i x get
    obtain ⟨j,hit,yes,rfl⟩ := recover_hit get
    obtain ⟨e,ne,m⟩ := chart.occ hit
    obtain ⟨a,rfl⟩ := (keep _).mp (by rw [ne]; exact yes)
    refine ⟨a,?_⟩
    rcases m with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · funext a b
    rw [D.principal]
    by_cases same : a=b
    · subst b; simp [Chords.Diagram.H,E]
    have neq : f a ≠ f b := fun e => same (inj _ _ e)
    apply Bool.eq_iff_iff.mpr
    rw [E.alternating same,D.alternating neq]
    exact or_congr
      (and_congr (lt (a:=b) (b:=a) (.inl rfl) (.inl rfl))
        (and_congr (lt (a:=a) (b:=b) (.inl rfl) (.inr rfl))
          (lt (a:=b) (b:=a) (.inr rfl) (.inr rfl))))
      (and_congr (lt (a:=a) (b:=b) (.inl rfl) (.inl rfl))
        (and_congr (lt (a:=b) (b:=a) (.inl rfl) (.inr rfl))
          (lt (a:=a) (b:=b) (.inr rfl) (.inr rfl))))

end Chart
end Qwe.Rauzy.PaperChord
