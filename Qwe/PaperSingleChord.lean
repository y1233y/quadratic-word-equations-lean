import Qwe.PaperInner
import Qwe.PaperChordDirection

/-! §11.1. A single chord restores one cycle exactly in the
same-direction case. Read both visits on the cycle of P. -/
namespace Qwe.Rauzy.PaperChord
open Marked Select Promote
variable {s : State}

private theorem diagonal {n : Nat} (D : Chords.Diagram n) (one : n = 1)
    (reg : D.Regular) (a : Fin n) : D.same a = true := by
  subst n
  cases eq : D.same a with
  | true => rfl
  | false =>
    have ker : D.Kernel (fun _ => true) := by
      intro i
      have l : List.finRange 1 = [a] := by rw [Subsingleton.elim a 0]; decide
      rw [Subsingleton.elim i a]
      simp [Chords.Diagram.dot,l,Chords.parity,Chords.Diagram.H,eq]
    exact Bool.noConfusion (reg _ ker a)

private theorem uniform {n : Nat} {D : Chords.Diagram n} {name : Fin n → Nat}
    {w : Row} (chart : Chart D name w) (one : n = 1) (reg : D.Regular)
    (a : Fin n) : ∃ b, ∀ x ∈ w, x.sign = b := by
  obtain ⟨x,y,m,k,_,_,eq⟩ := chart.ends a
  have same : x.sign = y.sign := beq_iff_eq.mp (eq.symm.trans (diagonal D one reg a))
  refine ⟨x.sign,?_⟩
  intro z hz
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨e,he⟩ := chart.all i z hit
  have ea : e = a := Fin.ext (by omega)
  subst e
  rcases he with rfl|rfl
  · rw [Option.some.inj (hit.symm.trans m)]
  · rw [Option.some.inj (hit.symm.trans k),same]

private theorem signs (x y : Bool) (A B : Prop) [Decidable A] [Decidable B]
    (eq : (!(x ^^ decide A)) = (y ^^ decide B)) :
    (x != y) = true ↔ (A ↔ B) := by
  cases x <;> cases y <;> by_cases a : A <;> by_cases b : B <;> simp_all

private theorem Board.equal_visits (P : Board) (v : Valid P.state) (b : Bool)
    (h : ∀ x ∈ P.word, x.sign = b) (e : Nat) (m : e ∈ P.extra) :
    Same P.state P.B.name P.C.name e := by
  have top := scanned P.A P.B P.C P.D P.U P.V P.W v.1
  have bot := scanned ⟨P.D.name,P.D.sign,P.gD⟩ ⟨P.B.name,!P.B.sign,P.gB⟩
    ⟨P.C.name,!P.C.sign,P.gC⟩ ⟨P.A.name,P.A.sign,P.gA⟩ P.R P.S P.T (v.2.nodup v.1)
  have z := (P.partition v).2.2.2.mem_iff.mp m
  have t : (!(seen P.state.1 P.B.name P.C.name e)) = b := by
    simp only [extra,names,List.mem_append,List.mem_map] at m
    rcases m with (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
    · rw [state,top.1 _ hx]
      exact h (turn x) (by simp [word,backward]; grind)
    · rw [state,top.2.1 _ hx,Bool.not_not]
      exact h x (by simp [word,hx])
    · rw [state,top.2.2 _ hx]
      exact h (turn x) (by simp [word,backward]; grind)
  have u : seen P.state.2 P.B.name P.C.name e = b := by
    simp only [lower,names,List.mem_append,List.mem_map] at z
    rcases z with (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
    · rw [state,bot.1 _ hx]
      exact h x (by simp [word,hx])
    · rw [state,bot.2.1 _ hx]
      exact h (turn x) (by simp [word,backward]; grind)
    · rw [state,bot.2.2 _ hx]
      exact h x (by simp [word,hx])
  unfold seen at t u
  exact signs _ _ _ _ (t.trans u.symm)

theorem single_chord (v : Proper s) (n : s.1.length = 5) (c : Clear s)
    (p : Base s) (one : cycles s = 1) : Twisted s := by
  obtain ⟨i,j,sh⟩ := p
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose v c sh
  have size := P.size
  have l : P.extra.length = 1 := by omega
  let a : Fin P.extra.length := ⟨0,by omega⟩
  obtain ⟨D,chart⟩ := P.index v.1
  obtain ⟨b,all⟩ := uniform chart l ((D.regular_iff_one (P.colors v chart)).mpr one) a
  have m : P.extra.get a ∈ P.extra := List.get_mem ..
  have miss : P.extra.get a ∉ P.base := fun h => (P.partition v.1).2.2.1 _ h m
  simp only [Board.base,List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
  have mem := P.top_perm.mem_iff.mpr (List.mem_append_right _ m)
  exact ⟨_,_,_,sh,⟨mem,miss.1,miss.2.2.2⟩,miss.2.1,miss.2.2.1,P.equal_visits v.1 b all _ m⟩

end Qwe.Rauzy.PaperChord
