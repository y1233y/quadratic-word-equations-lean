import Qwe.Block

/-! §5.3, Lemma 12. The two displayed prefix transfers and the
individual operations describe exactly one piece on balanced inputs.
The occurrence witness used when bounding the increase of H is
derived, never required by the rule. -/
namespace Qwe.Signed

/-- The winning row is written first. The winner occurs in both rows.
The moved prefix is nonempty, but the remainder before the other
occurrence of the winner may be empty (a full positive rotation). -/
inductive RunPrefix : Eqn → Eqn → Prop where
  | positive {x : Nat} {b : Bool} {u d v w : Row} (ne : d ≠ []) :
      RunPrefix ((.var x,b)::u, d ++ (v ++ (.var x,b)::w))
                ((.var x,b)::u, (v ++ d) ++ (.var x,b)::w)
  | negative {x : Nat} {b : Bool} {u d v w : Row} (ne : d ≠ []) :
      RunPrefix ((.var x,b)::u, d ++ (v ++ (.var x,!b)::w))
                ((.var x,b)::u, v ++ (.var x,!b)::(bar d ++ w))

/-- Put the selected equation first. Permutations of equations and
changes of names or reference signs are handled separately by Pieces. -/
inductive PaperPiece : Sys → Sys → Prop where
  | move {e f : Eqn} {s t : Sys} (m : Move e s f t) : PaperPiece (e::s) (f::t)
  | drop (s : Sys) : PaperPiece (([],[])::s) s
  | top {e f : Eqn} {s : Sys} (p : RunPrefix e f) : PaperPiece (e::s) (f::s)
  | bottom {e f : Eqn} {s : Sys} (p : RunPrefix e.swap f.swap) : PaperPiece (e::s) (f::s)

variable {s t : Sys} {e f : Eqn}

private theorem RunPrefix.block (p : RunPrefix e f) : TopBlock e f := by
  cases p with
  | @positive x b u d v w _ =>
    exact ⟨x,b,u,rfl,rfl,d,v,w,b,(List.append_assoc ..).symm,by simp⟩
  | @negative x b u d v w _ =>
    exact ⟨x,b,u,rfl,rfl,d,v,w,!b,(List.append_assoc ..).symm,by simp⟩

theorem PaperPiece.balanced (p : PaperPiece s t) (bal : Balanced s) : Balanced t := by
  cases p with
  | move m => exact m.balanced bal
  | drop =>
    apply balanced_of_bounds
    intro i
    simpa using bal.bounds i
  | top a => exact a.block.balanced bal
  | bottom a => exact SideBlock.balanced (side := true) a.block bal

/- Swapping the selected rows need not preserve the left/right
balance of the entire system. The total occurrence bound survives
the swap and suffices to locate the two copies of an internal winner. -/
private def TwiceAtMost (s : Sys) := ∀ x, L x s + R x s ≤ 2

private theorem twice_of_balanced (bal : Balanced s) : TwiceAtMost s := by
  intro x
  have := bal.bounds x
  omega

private theorem TwiceAtMost.swap (h : TwiceAtMost (e::s)) : TwiceAtMost (e.swap::s) := by
  intro x
  have := h x
  simp only [L_cons,R_cons,Prod.fst_swap,Prod.snd_swap] at this ⊢
  omega

private theorem internal_free {x : Nat} {b c : Bool} {u d v w : Row}
    (h : TwiceAtMost (((.var x,b)::u, d ++ (v ++ (.var x,c)::w))::s)) :
    Free x d ∧ Free x u ∧ Free x v ∧ Free x w ∧ FreeSys x s := by
  have a := h x
  simp only [L_cons,R_cons,count_cons,count_append,bit,↓reduceIte] at a
  exact ⟨(zero_iff_free ..).mp (by omega), (zero_iff_free ..).mp (by omega),
    (zero_iff_free ..).mp (by omega), (zero_iff_free ..).mp (by omega),
    free_of_zero (by omega) (by omega)⟩

private theorem RunPrefix.piece (p : RunPrefix e f) (h : TwiceAtMost (e::s)) :
    Piece (e::s) (f::s) := by
  cases p with
  | positive ne =>
    obtain ⟨hd,hu,hv,hw,hs⟩ := internal_free h
    exact Piece.positive ne hd hu hv hw hs
  | negative ne =>
    obtain ⟨hd,hu,hv,hw,hs⟩ := internal_free h
    exact Piece.negative ne hd hu hv hw hs

theorem PaperPiece.piece (p : PaperPiece s t) (bal : Balanced s) : Piece s t := by
  cases p with
  | move m => exact m.elementaryPiece bal
  | drop => exact .drop _
  | top a => exact a.piece (twice_of_balanced bal)
  | @bottom e f s a =>
    have ne : e.swap ≠ ([],[]) := by
      have aux {u v : Eqn} (p : RunPrefix u v) : u ≠ ([],[]) := by cases p <;> simp
      exact aux a
    simpa only [Prod.swap_swap] using
      Piece.flip ne (a.piece (twice_of_balanced bal).swap)

/-- Move.flip exchanges all rows. A substitution also commutes with
swapping just the other equations. This lets us flip only the selected one. -/
private theorem Move.swap_rest (m : Move e s f t) : Move e (flipAll s) f (flipAll t) := by
  induction m with
  | erase => rw [replace_flip]; exact .erase
  | cancel => exact .cancel
  | extend hy => rw [replace_flip]; exact .extend hy
  | flip _ ih => exact .flip ih

private theorem PaperPiece.swap {u v a b : Row}
    (p : PaperPiece ((u,v)::s) ((a,b)::t)) (sel : (u,v) ≠ ([],[])) :
    PaperPiece ((v,u)::s) ((b,a)::t) := by
  cases p with
  | move m => exact .move (by simpa using m.swap_rest.flip)
  | drop => exact False.elim (sel rfl)
  | top a => exact .bottom a
  | bottom a => exact .top a

/-- In the block case a singleton is one elementary extension.
Otherwise the rule supplies the second occurrence of the winner,
and the substitution reduces to one of the two prefix formulas. -/
private theorem classify_piece (p : Piece s t) (h : TwiceAtMost s) : PaperPiece s t := by
  induction p with
  | erase x b u v s =>
    simp only [replaceSys_cons,replace_cons,remove_token,↓reduceIte,List.nil_append]
    exact .move .erase
  | cancel => exact .move .cancel
  | drop => exact .drop _
  | @block x b d u v s rule free _ =>
    rcases rule with ⟨ne,one|⟨c,mem⟩⟩
    · obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp one
      exact .move (.extend (free y List.mem_cons_self))
    obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp mem
    obtain ⟨_,hu,hv,hw,hs⟩ := internal_free h
    rw [replace_free hu,replace_append,replace_free hv,replace_cons,replace_free hw,
      replace_free_sys hs]
    by_cases eq : c = b
    · subst c
      rw [replace_winner]
      simpa only [List.append_assoc,List.singleton_append] using
        (PaperPiece.top (s := s)
          (RunPrefix.positive (x := x) (b := b) (u := u) (v := v) (w := w) ne))
    have mate : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    rw [replace_mate,List.cons_append]
    exact .top (.negative ne)
  | flip sel _ ih => exact (ih h.swap).swap sel

theorem piece_iff_paperPiece (bal : Balanced s) : Piece s t ↔ PaperPiece s t :=
  ⟨fun p => classify_piece p (twice_of_balanced bal), fun p => p.piece bal⟩

theorem Piece.balanced (p : Piece s t) (bal : Balanced s) : Balanced t :=
  ((piece_iff_paperPiece bal).mp p).balanced bal

end Qwe.Signed
