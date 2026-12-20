import Qwe.PaperProjectionLap
import Qwe.PaperChord
import Qwe.Incoming
import Qwe.ReversibleClear

/-! The two small projection tests, §§11.1 and 14.2. -/
namespace Qwe.Rauzy.Near
open Select Inversion Promote Marked
variable {s t u : State} {a b : Nat}

theorem positive (v : Proper s) : 1 ≤ s.1.length := by
  have hit := List.length_pos_of_mem (show X s ∈ names s.1 from x_mem v)
  simp [names] at hit; exact hit

theorem length {k} (c : Cost k s t) : s.1.length = t.1.length := by
  obtain ⟨_,_,h,e,_⟩ := c
  exact h.length.trans e.length

def fiveCost := SmallSize.bound 6 * 2
def radius := SmallSize.bound 7 + fiveCost + 12

theorem active_round (v : Proper s) (high : 6 ≤ mu s) (hit : ActiveFive s) :
    ∃ t, Proper t ∧ seven t ∧ Travel (fiveCost * s.1.length) s t ∧
      Travel (fiveCost * s.1.length) t s := by
  obtain ⟨t,go,back,vt,c,f⟩ := Seven.remove_tails Seven.six v hit
  have h := Marked.high (.edge v vt go.cost) high
  have cap : SmallSize.bound 6 * tails s ≤ fiveCost * s.1.length := by
    rw [fiveCost,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (tails_bound v)
  exact ⟨_,vt,PaperChord.seven_of_five vt h c f,go.mono cap,back.mono cap⟩

theorem active_small (v : Proper t) (size : t.1.length = 5) (h : Base t)
    (f : Full (mat t) (names t.1)) : ActiveFive t := by
  obtain ⟨i,j,p⟩ := h
  have existsOther : ∃ e ∈ names t.1, e ∉ [X t,Y t,i,j] := by
    apply Classical.byContradiction
    intro no
    have le := v.1.1.length_le_of_subset (l₂ := [X t,Y t,i,j])
      (fun e m => Classical.byContradiction fun out => no ⟨e,m,out⟩)
    simp [names,size] at le
  obtain ⟨e,m,ne⟩ := existsOther
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  have o : Other t e := ⟨m,ne.1,ne.2.1⟩
  have perm : [X t,Y t,i,j,e].Perm (names t.1) := by
    apply Finite.perm_subset (five_nd v p o ne.2.2.1 ne.2.2.2) _ (by simp [names,size])
    intro k mk
    change k ∈ [X t,Y t,i,j] ++ [e] at mk
    rcases List.mem_append.mp mk with left|right
    · exact p.sub v left
    · obtain rfl := List.mem_singleton.mp right
      exact m
  refine ⟨i,j,e,p,o,⟨m,?_⟩,ne.2.2.1,ne.2.2.2,f.perm perm.symm⟩
  intro outer
  obtain ⟨z,arm⟩ := arm_of_not_clear v (fun c => (c.inside v _ m).2 outer)
  have hit := perm.mem_iff.mpr arm.1.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · exact arm.1.2.1 rfl
  · exact arm.1.2.2 rfl
  · exact arm.2.elim (fun x => x.2 p.one.2.2) (fun x => x.1 p.one.2.1)
  · exact arm.2.elim (fun x => x.2 p.two.2.2) (fun x => x.1 p.two.2.1)
  · exact (inside_arm arm).2 outer

/-- Lemma 30. Both paths use the original gap contents, including empty gaps. -/
theorem fiveback (v : Proper s) (hi : 6 ≤ mu s) (pr : Projects s t)
    (vt : Proper t) (size : t.1.length = 5) (one : cycles t = 1) (base : projectsP t) :
    ∃ w, Proper w ∧ seven w ∧ Travel (fiveCost * s.1.length) s w ∧
      Travel (fiveCost * s.1.length) w s := by
  obtain ⟨_,⟨k,_,x,y,m⟩,z⟩ := base
  have vis : VisibleP t := ⟨k,x,y,by rw [Bare,m.blank_restrict]; exact z⟩
  exact active_round v hi ((pr.embedding v vt).active vt
    (active_small vt size (base_of_visible vt vis) (full_of_one_cycle vt one)))

theorem incoming (v : Proper s) (hi : 6 ≤ mu s) (pr : Projects s t)
    {w : State} {as : List Act} (p : Path u as w) (vv : Proper u) (h : Bare w t)
    (hit : ActiveFive u) (le : as.length ≤ 12) :
    ∃ z, Proper z ∧ seven z ∧ Cost ((fiveCost + 12) * s.1.length) z s := by
  obtain ⟨r,bs,f,path,vr,emb,cap⟩ := Incoming.lift v pr p vv h
  have high := Marked.high (Linked.edge vr v (Cost.of_path path)).symm hi
  obtain ⟨z,vz,sz,_,back⟩ := active_round vr high (emb.active vv hit)
  have tot := back.cost.trans ((Cost.of_path path).mono (Nat.le_trans cap le))
  refine ⟨_,vz,sz,tot.mono ?_⟩
  rw [path.length,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (positive v)) _

theorem small_loop_visible (v : Proper s) (pr : Projects s t) (n : t.1.length ≤ 7)
    {w : State} {as bs : List Act} (p : Path t as u) (q : Path u bs w)
    (e : Bare t w) (vis : VisibleP u) :
    ∃ z, Proper z ∧ VisibleP z ∧ Cost (SmallSize.bound 7) s z ∧ Cost (SmallSize.bound 7) z s := by
  obtain ⟨_,d,_,_,m⟩ := pr
  obtain ⟨big,go,back⟩ := Paper.projection_lap m v n p q e
  exact ⟨_,big,vis.expand (p.valid m.valid) big.1,go,back⟩

end Qwe.Rauzy.Near
