import Qwe.SignedCount

/-! Classification of the signed steps. A winning internal name transfers
one opposing token. An external win, erasure, or cancellation shortens the
selected equation. -/
namespace Qwe.Signed

private def twist : Sys → Sys
  | [] => []
  | e::s => e :: flipAll s

private theorem Visible.twistRows {s : Sys} {d : Row} (v : Visible s d) :
    Visible (twist s) d := by
  induction v with
  | empty => exact .empty
  | constant => exact .constant _ _
  | flipped _ ih => exact .flipped ih
  | @left d u v w m =>
    cases s with
    | nil => contradiction
    | cons e s =>
      rcases List.mem_cons.mp m with h | h
      · exact .left (List.mem_cons.mpr (.inl h))
      · exact .right (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.swap) h))
  | @right d u v w m =>
    cases s with
    | nil => contradiction
    | cons e s =>
      rcases List.mem_cons.mp m with h | h
      · exact .right (List.mem_cons.mpr (.inl h))
      · exact .left (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.swap) h))

theorem replace_flip (σ : Substitution) (s : Sys) :
    flipAll (replaceSys σ s) = replaceSys σ (flipAll s) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [replaceSys_cons,flip_cons,flip_cons,replaceSys_cons,ih]
    rfl

theorem Piece.mirror {s t : Sys} (p : Piece s t) : Piece (flipAll s) (flipAll t) := by
  induction p with
  | erase x b u v s =>
    rw [replaceSys_cons,flip_cons,flip_cons,replace_flip]
    exact .flip (by simp) (.erase x b u v (flipAll s))
  | cancel => exact .cancel _ _ _ _ _
  | drop => exact .drop _
  | block rule free copy =>
    have alt := copy.twistRows
    rw [twist,replace_flip] at alt
    rw [flip_cons,flip_cons,replace_flip]
    exact .flip (by simp) (.block rule free alt)
  | flip selected _ ih => exact .flip (fun h => selected (congrArg Prod.swap h)) ih

private theorem visible_of_mem {s : Sys} {x : Nat}
    (m : 0 < L x s) (b : Bool) : Visible s [(.var x,b)] := by
  have notFree : ¬Free x (s.flatMap Prod.fst) := by
    rw [← zero_iff_free]
    exact Nat.ne_of_gt m
  simp only [Free,Classical.not_forall,Classical.not_not] at notFree
  obtain ⟨⟨a,d⟩,mem,eq⟩ := notFree
  change a = .var x at eq
  subst a
  obtain ⟨⟨u,v⟩,he,hu⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,q,ee⟩ := List.mem_iff_append.mp hu
  change u = _ at ee
  subst u
  have hv : Visible s [(.var x,d)] := .left (u := p) (v := q) (w := v)
    (by simpa only [List.append_assoc,List.singleton_append] using he)
  cases b <;> cases d
  · exact hv
  · exact .flipped hv
  · exact .flipped hv
  · exact hv

theorem Move.elementaryPiece {e f : Row × Row} {s t : Sys} (m : Move e s f t)
    (bal : Balanced (e::s)) : Piece (e::s) (f::t) := by
  induction m with
  | @erase x b u v s =>
    have p := Piece.erase x b u v s
    simpa only [replaceSys_cons,replace_cons,remove_token,↓reduceIte,List.nil_append] using p
  | cancel => exact .cancel _ _ _ _ _
  | @extend x b y u v s hy =>
    apply Piece.single hy
    rcases y with ⟨_ | _,d⟩
    · rename_i j
      apply visible_of_mem
      have eq := bal.bounds j
      simp only [L_cons,R_cons,count_cons] at eq ⊢
      rw [ext_count,ext_L]
      have self : bit j (.var j,d) = 1 := by simp [bit]
      rw [self] at eq
      omega
    · exact .constant _ _
  | flip _ ih =>
    have old := bal.flip
    rw [← flip_cons,flip_flip] at old
    exact (ih old).mirror

theorem Move.piece {e f : Row × Row} {s t : Sys} (m : Move e s f t)
    (bal : Balanced (e::s)) : AtMostOne (e::s) (f::t) :=
  .one (m.elementaryPiece bal)

private theorem internal {x : Nat} {b : Bool} {y : Token} {u v : Row}
    (hy : y.1 ≠ .var x) (hu : Free x u) (one : count x v = 1) :
    Transfer ((.var x,b)::u,y::v)
      ((.var x,b)::replaceRow (prepend x b [y]) u,replaceRow (prepend x b [y]) v) := by
  obtain ⟨d,p,w,rfl⟩ := find_token (show 0 < count x v by omega)
  rw [count_append,count_cons] at one
  have self : bit x (.var x,d) = 1 := by simp [bit]
  have hp : Free x p := (zero_iff_free _ _).mp (by omega)
  have hw : Free x w := (zero_iff_free _ _).mp (by omega)
  rw [replace_free hu,replace_append,replace_free hp,replace_cons,replace_free hw]
  by_cases eq : d = b
  · subst d
    rw [replace_winner]
    exact .positive hy hu hp hw
  · have ne : d = !b := by cases b <;> cases d <;> simp_all
    subst d
    rw [replace_mate]
    exact .negative hy hu hp hw

theorem Move.shape {e f : Row × Row} {s t : Sys} (m : Move e s f t)
    (bal : Balanced (e::s)) :
    span f < span e ∨ (t = s ∧ Transfer e f) := by
  induction m with
  | @erase x b u v s =>
    have l := erase_len x u
    have r := erase_len x v
    apply Or.inl
    simp only [span,List.length_cons]
    omega
  | cancel => left; simp [span]; omega
  | @extend x b y u v s hy =>
    obtain ⟨hu,hs,hv⟩ := opposing_bounds bal hy
    by_cases has : count x v = 1
    · exact .inr ⟨replace_free_sys (free_of_zero hs (by omega)) _ _,
        internal hy ((zero_iff_free _ _).mp hu) has⟩
    · left
      simp only [span,List.length_cons,ext_length]
      omega
  | flip _ ih =>
    have old := bal.flip
    rw [← flip_cons,flip_flip] at old
    rcases ih old with drop | ⟨eq,tr⟩
    · exact .inl (by simpa using drop)
    · exact .inr ⟨congrArg flipAll eq,tr.flip⟩

theorem Transfer.move {e f : Row × Row} {s : Sys}
    (m : Transfer e f) (bal : Balanced (e::s)) : Move e s f s := by
  induction m generalizing s with
  | @positive x b y u v w hy hu hv hw =>
    obtain ⟨_,ls,rs⟩ := opposing_bounds bal hy
    simp [bit] at rs
    have fs := free_of_zero ls (show R x s = 0 by omega)
    have step := Move.extend (u := u) (v := v ++ (.var x,b)::w) (s := s) (b := b) hy
    rw [replace_free hu,replace_append,replace_free hv,replace_cons,replace_winner,
        replace_free hw,replace_free_sys fs] at step
    exact step
  | @negative x b y u v w hy hu hv hw =>
    obtain ⟨_,ls,rs⟩ := opposing_bounds bal hy
    simp [bit] at rs
    have fs := free_of_zero ls (show R x s = 0 by omega)
    have step := Move.extend (u := u) (v := v ++ (.var x,!b)::w) (s := s) (b := b) hy
    rw [replace_free hu,replace_append,replace_free hv,replace_cons,replace_mate,
        replace_free hw,replace_free_sys fs] at step
    exact step
  | flip _ ih =>
    have old := bal.flip
    rw [flip_cons,Prod.swap_swap] at old
    simpa using (ih old).flip

theorem Transfer.balanced {e f : Row × Row} {s : Sys}
    (m : Transfer e f) (bal : Balanced (e::s)) : Balanced (f::s) :=
  (m.move bal).balanced bal

theorem Segment.balanced {e f : Row × Row} {s : Sys}
    (m : Segment e f) (bal : Balanced (e::s)) : Balanced (f::s) := by
  induction m with
  | refl => exact bal
  | cons tr _ ih => exact ih (tr.balanced bal)

end Qwe.Signed
