import Qwe.PaperEntryLift

/-! §10.3. After clearing the tails, split using the chord matrix.
In the crossing case use the three six-name components and the
exceptional fourteen-move word, then lift and apply §8.3 again. -/
namespace Qwe.Rauzy.Marked
open Promote

theorem paper_entry_path {s : State} (v : Proper s) (hi : 6 ≤ mu s)
    (neg : BothNegative s) (fail : ¬conditionA s) :
    ∃ as t, Path s as t ∧ runs as ≤ 77 * s.1.length ∧ as.length ≤ 77 * s.1.length ^ 2 ∧
      Proper t ∧ seven t := by
  obtain ⟨as,u,p,r,n,vu,vis,_⟩ := entry_four v neg fail
  have first : Travel 14 s u := ⟨as,p,r,n⟩
  have base := base_of_visible vu vis
  obtain ⟨w,legs,vw,c,b⟩ := PaperEntry.clear_tails vu base
  have large := high (.edge v vw (first.trans legs).cost) hi
  obtain ⟨t,last,vt,q⟩ := PaperEntry.reach_seven vw large c
    (PaperChord.first_split vw large c b)
  have le := Promote.budget vu base
  have pos : 1 ≤ s.1.length := by rw [p.length]; omega
  have total : 14 + 10 * tails u + 70 ≤ 77 * s.1.length := by rw [←p.length] at le; omega
  obtain ⟨bs,path,num,len⟩ := ((first.trans legs).trans last).mono total
  rw [Nat.mul_assoc,←Nat.pow_two] at len
  exact ⟨bs,t,path,num,len,vt,q⟩

theorem paper_entry {a b : Nat} (le : a ≤ b) : (geometry a b le).Entry 77 := by
  intro _ s _ hi reg neg fail
  obtain ⟨_,t,p,r,_,vt,q⟩ := paper_entry_path reg.1 (high reg.2.2 hi) neg fail
  exact ⟨t,vt,q,(Cost.of_path p).mono r⟩

end Qwe.Rauzy.Marked
