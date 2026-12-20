import Qwe.PaperChord
import Qwe.SevenClear
import Qwe.SevenHigh

/-! Preparation from either end of the desired connection. All the
trips in this file are literal paths, including the return paths. -/
namespace Qwe.Rauzy.Seven
open Promote

variable {s t : State}

/-- A full five-name projection containing P with both tails empty
and sufficient rank for a seven-name extension. -/
structure Prepared (s : State) : Prop where
  high : 6 ≤ Marked.mu s
  clear : Clear s
  five : Five s

theorem Prepared.marked (p : Prepared s) (v : Proper s) : Marked.seven s :=
  PaperChord.seven_of_five v p.high p.clear p.five

/-- The geometric invariant after each deletion. Only the two empty
tails and a direct projection to Q are needed for the induction. -/
structure ClearBase (s : State) : Prop where
  clear : Clear s
  base : ∃ t, Marked.Projects s t ∧ Marked.Q t

theorem Prepared.base (p : Prepared s) (v : Proper s) : ClearBase s :=
  ⟨p.clear,PaperChord.project_seven_of_five v p.high p.clear p.five⟩

theorem ClearBase.marked (p : ClearBase s) : Marked.seven s := by
  obtain ⟨t,pr,q⟩ := p.base
  exact ⟨t,t,t,[],[],pr,q.2.1,.nil _,q,.nil _,Equivalent.refl _⟩

theorem size_lower (h : Marked.seven s) : 7 ≤ s.1.length := by
  obtain ⟨t,_,_,_,_,⟨_,_,_,_,m⟩,n,_⟩ := h
  have le := m.valid.1.length_le_of_subset (l₂ := names s.1)
    (by rw [m.left]; exact fun _ hi => (List.mem_filter.mp hi).1)
  simpa [names,n] using le

def prepCost := SmallSize.bound 7 * 2 + SmallSize.bound 6 * 2

private theorem prep_bound (k b n t : Nat) (pos : 1 ≤ n) (le : t ≤ 2*n) :
    k + k + b * t ≤ (k * 2 + b * 2) * n := by
  rw [Nat.add_mul, Nat.mul_assoc b, ←Nat.mul_two]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.mul_le_mul_left b le)

theorem prepare_from_six (six : Exchange6) (v : Proper s) (h : Marked.seven s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Prepared t ∧
      runs as ≤ prepCost * s.1.length ∧ runs bs ≤ prepCost * s.1.length := by
  have high := marked_high v h
  have len := size_lower h
  obtain ⟨u,as,bs,p,q,vu,o,x,y⟩ := visit v h
  obtain ⟨w,cs,ds,r,z,vw,f,a,b⟩ := to_five vu o
  obtain ⟨t,⟨es,g,up,_⟩,⟨fs,l,down,_⟩,vt,cl,ft⟩ := remove_tails six vw f
  have forward := (p.append r).append g
  have ret := l.append (z.append q)
  have le := tails_bound vw
  rw [←r.length,←p.length] at le
  have bound := prep_bound (SmallSize.bound 7) (SmallSize.bound 6) s.1.length
    (tails w) (by omega) le
  have hi := Marked.high (.edge v vt (Cost.of_path forward)) high
  refine ⟨t,_,_,forward,ret,vt,⟨hi,cl,ft⟩,?_,?_⟩
  · exact Nat.le_trans (runs_append_le _ _) (Nat.le_trans
      (Nat.add_le_add (Nat.le_trans (runs_append_le _ _) (Nat.add_le_add x a)) up) bound)
  · apply Nat.le_trans (runs_append_le _ _)
    rw [Nat.add_comm]
    exact Nat.le_trans
      (Nat.add_le_add (Nat.le_trans (runs_append_le _ _) (Nat.add_le_add b y)) down) bound

end Qwe.Rauzy.Seven
