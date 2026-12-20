import Qwe.PaperSameDirection
import Qwe.PaperChord

/-! §§9.3 and 14.2. Read the orientations of the six blocks of the expanded
cycle of P. With no same-direction chord, an extra name is negative
exactly when it lies between the distinguished names on just one row. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Marked
variable {s : State} {i j e : Nat}

def seen (r : Row) (i j e : Nat) : Bool :=
  signAt r e ^^ decide ((names r).idxOf i < (names r).idxOf e ∧
    (names r).idxOf e < (names r).idxOf j)

theorem scanned (a b c d : Cell) (u v w : Row)
    (nd : (names (a :: (u ++ b :: (v ++ c :: (w ++ [d]))))).Nodup) :
    let read := seen (a :: (u ++ b :: (v ++ c :: (w ++ [d])))) b.name c.name
    (∀ x ∈ u, read x.name = x.sign) ∧ (∀ x ∈ v, read x.name = !x.sign) ∧
      (∀ x ∈ w, read x.name = x.sign) := by
  let l := names (a :: (u ++ b :: (v ++ c :: (w ++ [d]))))
  have k : l.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    rwa [nd.idxOf_getElem,nd.idxOf_getElem]
  have p : (a.name :: (names u ++ b.name :: (names v ++ c.name :: (names w ++ [d.name])))).Pairwise
      (fun x y => l.idxOf x < l.idxOf y) := by simpa [l,names] using k
  simp only [List.pairwise_cons,List.pairwise_append] at p
  rcases p with ⟨_,_,⟨ltV,_,⟨ltW,_⟩,gtV⟩,gtU⟩
  refine ⟨?_,?_,?_⟩ <;> intro x m
  · have lt : l.idxOf x.name < l.idxOf b.name :=
      gtU _ (List.mem_map_of_mem m) _ List.mem_cons_self
    have n : ¬ l.idxOf b.name < l.idxOf x.name := by omega
    unfold l at n
    simp [seen,signAt_mem nd (x := x) (by simp [m]),n]
  · have lo : l.idxOf b.name < l.idxOf x.name :=
      ltV _ (List.mem_append_left _ (List.mem_map_of_mem m))
    have hi : l.idxOf x.name < l.idxOf c.name :=
      gtV _ (List.mem_map_of_mem m) _ List.mem_cons_self
    unfold l at lo hi
    simp [seen,signAt_mem nd (x := x) (by simp [m]),lo,hi]
  · have lt : l.idxOf c.name < l.idxOf x.name :=
      ltW _ (List.mem_append_left _ (List.mem_map_of_mem m))
    have n : ¬ l.idxOf x.name < l.idxOf c.name := by omega
    unfold l at n
    simp [seen,signAt_mem nd (x := x) (by simp [m]),n]

namespace Board
variable (P : Board)

private theorem label (v : Valid P.state) (x : Cell) (m : x ∈ P.word) :
    x.sign = !(seen P.state.1 P.B.name P.C.name x.name) ∨
    x.sign = seen P.state.2 P.B.name P.C.name x.name := by
  have top := scanned P.A P.B P.C P.D P.U P.V P.W v.1
  have bot := scanned ⟨P.D.name,P.D.sign,P.gD⟩ ⟨P.B.name,!P.B.sign,P.gB⟩
    ⟨P.C.name,!P.C.sign,P.gC⟩ ⟨P.A.name,P.A.sign,P.gA⟩ P.R P.S P.T (v.2.nodup v.1)
  simp only [word,List.mem_append,backward,List.mem_map,List.mem_reverse] at m
  rcases m with m|m|m|⟨z,m,rfl⟩|⟨z,m,rfl⟩|⟨z,m,rfl⟩
  · exact .inr (bot.1 _ m).symm
  · exact .inl (by rw [state,top.2.1 _ m,Bool.not_not])
  · exact .inr (bot.2.2 _ m).symm
  · exact .inl (congrArg Bool.not (top.2.2 _ m).symm)
  · exact .inr (bot.2.1 _ m).symm
  · exact .inl (congrArg Bool.not (top.1 _ m).symm)

theorem along {D : Chords.Diagram P.extra.length} (v : Valid P.state)
    (chart : Chart D P.extra.get P.word) (k : Fin P.extra.length) (op : D.same k = false) :
    seen P.state.1 P.B.name P.C.name (P.extra.get k) =
    seen P.state.2 P.B.name P.C.name (P.extra.get k) := by
  obtain ⟨x,y,m,n,a,b,same⟩ := chart.ends k
  have h := P.label v x (List.mem_of_getElem? m)
  have l := P.label v y (List.mem_of_getElem? n)
  rw [a] at h
  rw [b] at l
  rw [same] at op
  grind
end Board

theorem Twisted.project (h : Twisted s) (v : Proper s) (hi : 6 ≤ mu s) (cl : Clear s) :
    ∃ t, Projects s t ∧ Q t := by
  obtain ⟨i,j,e,p,o,ni,nj,same⟩ := h
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose v cl p
  have miss : e ∉ P.base := by
    have na : e ≠ P.A.name := o.2.1
    have nd : e ≠ P.D.name := o.2.2
    simp [Board.base,na,nd,ni,nj]
  have mem := (List.mem_append.mp (P.top_perm.mem_iff.mp o.1)).resolve_left miss
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨D,chart⟩ := P.index v.1
  have agree : D.same a = true := by
    cases h : D.same a
    · have bad := P.along v.1 chart a h
      unfold seen at bad
      unfold Same U V Select.Neg Negative.negative forget strip at same
      grind
    rfl
  obtain ⟨t,pr,q,_⟩ := P.twist v hi cl p chart a agree
  exact ⟨t,pr,q⟩

theorem Twisted.seven (h : Twisted s) (v : Proper s) (hi : 6 ≤ mu s)
    (cl : Clear s) : Marked.seven s := by
  obtain ⟨t,pr,q⟩ := h.project v hi cl
  exact ⟨t,t,t,[],[],pr,q.2.1,.nil _,q,.nil _,Equivalent.refl _⟩

end Qwe.Rauzy.PaperChord
