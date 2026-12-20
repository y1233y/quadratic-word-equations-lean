import Qwe.SignedFinish
import Qwe.PaperPieceRule

/-! §5.3, Lemma 12. The interface counts exactly the moves in the
paper. No visibility certificate for the reverse step is an input.
A signed renaming preserves balance, as does every counted move. -/
namespace Qwe.Signed

variable {s t : Sys} {σ : Substitution} {k : Nat}

theorem IsRenaming.balanced (ok : IsRenaming σ) (bal : Balanced s) :
    Balanced (replaceSys σ s) := by
  obtain ⟨f,d,inj,sur,act⟩ := ok
  apply balanced_of_bounds
  intro j
  obtain ⟨i,rfl⟩ := sur j
  have faithful (a b : Nat) : f a = f b ↔ a = b :=
    ⟨inj a b,congrArg f⟩
  have row (u : Row) : count (f i) (replaceRow σ u) = count i u := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [replace_cons,count_append,ih,count_cons]
      rcases a with ⟨x|x,b⟩ <;> cases b <;>
        simp [replaceToken,act,bar,bit,faithful]
  have both (r : Sys) :
      L (f i) (replaceSys σ r) = L i r ∧ R (f i) (replaceSys σ r) = R i r := by
    induction r with
    | nil => exact ⟨rfl,rfl⟩
    | cons e r ih => simp only [replaceSys_cons,L_cons,R_cons,row,ih.1,ih.2,and_self]
  rw [(both s).1,(both s).2]
  exact bal.bounds i

/-- A literal derivation. The only free operations are permutations of
the equations and signed renamings. An empty equation costs one piece. -/
inductive PaperPieces : Sys → Nat → Prop where
  | done : PaperPieces [] 0
  | step {s t : Sys} {k : Nat} (part : PaperPiece s t) (tail : PaperPieces t k) :
      PaperPieces s (k+1)
  | perm {s t : Sys} {k : Nat} (order : s.Perm t) (tail : PaperPieces t k) :
      PaperPieces s k
  | rename {s : Sys} {k : Nat} (σ : Substitution) (ok : IsRenaming σ)
      (tail : PaperPieces (replaceSys σ s) k) : PaperPieces s k

theorem Pieces.toPaper (p : Pieces s k) (bal : Balanced s) : PaperPieces s k := by
  induction p with
  | done => exact .done
  | step part _ ih => exact .step ((piece_iff_paperPiece bal).mp part) (ih (part.balanced bal))
  | perm order _ ih => exact .perm order (ih (bal.perm order))
  | rename σ ok _ ih => exact .rename σ ok (ih (ok.balanced bal))

/-- Recover the copy of every transferred prefix needed when undoing
the derivation. Neither the system nor the number of pieces changes. -/
theorem PaperPieces.certify (p : PaperPieces s k) (bal : Balanced s) : Pieces s k := by
  induction p with
  | done => exact .done
  | step part _ ih => exact .step ((piece_iff_paperPiece bal).mpr part) (ih (part.balanced bal))
  | perm order _ ih => exact .perm order (ih (bal.perm order))
  | rename σ ok _ ih => exact .rename σ ok (ih (ok.balanced bal))

theorem pieces_iff_paperPieces (bal : Balanced s) : Pieces s k ↔ PaperPieces s k :=
  ⟨fun h => h.toPaper bal,fun h => h.certify bal⟩

end Qwe.Signed
