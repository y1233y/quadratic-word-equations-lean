import Qwe.MatchingWin

/-! The directed gap labels are retained throughout an ordinary path. -/
namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m m' : Place} {s t : State} {b : Bool} {w l l' : Row}

private theorem aux_link (m : Place) (z : Point) (v : Valid (w,l)) (d : Distinct (w,l)) :
    (initial m z l, front m z l) ∈ auxiliary m z w := by
  obtain ⟨x,y,us,vs,k,h,ne⟩ := d
  change names w = x :: us at k
  change names l = y :: vs at h
  cases w with
  | nil => contradiction
  | cons a w =>
    cases l with
    | nil => contradiction
    | cons c l =>
      have eq := (List.cons.inj k).1
      have eq' := (List.cons.inj h).1
      have mem : c.name ∈ names (a :: w) := v.2.mem_iff.mpr List.mem_cons_self
      have ma : c.name ∈ names w := by
        rcases List.mem_cons.mp mem with e | e
        · exact False.elim (ne (eq.symm.trans (e.symm.trans eq')))
        · exact e
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨c.name,ma,?_⟩
      cases flag : c.sign <;> simp [initial,front,entry,exit,mates,flag]

private theorem head_gap {z : Point} {g : List Arc} (win : Win w l l')
    (h : (gaps m z l).Perm g) (u : Update m m' z w l l') :
    ∃ y ys, l = y::ys ∧ (front m z l, initial m' z l',y.gap) ∈ g := by
  rw [u.meet]
  cases win <;> exact ⟨_,_,rfl,h.mem_iff.mp List.mem_cons_self⟩

theorem top_formula (h : Displays F m (w,l)) (v : Valid (w,l)) (win : Win w l l')
    (ok : Distinct (w,l')) :
    ∃ n, Displays F n (w,l') ∧ Formula F m n (w,l) false (w,l') := by
  obtain ⟨n,u⟩ := win_update win v h.meet
  have hl : (gaps n F.root w).Perm F.top := u.retained.symm ▸ h.top
  have vt : Valid (w,l') := ⟨v.1,v.2.trans win.order⟩
  have link := aux_link n F.root vt ok
  rw [u.fixed] at link
  exact ⟨n,⟨u.start.trans u.meet.symm,hl,u.changed.trans h.bottom⟩,
    ⟨u.fixed,u.winner,head_gap win h.bottom u,link⟩⟩

def Frame.swap (F : Frame) : Frame := ⟨F.root,F.bottom,F.top⟩

theorem Displays.swap (h : Displays F m s) : Displays F.swap m s.swap :=
  ⟨h.meet.symm,h.bottom,h.top⟩

private theorem swapped (d : Distinct s) : Distinct s.swap := by
  obtain ⟨x,y,u,v,h,k,ne⟩ := d
  exact ⟨y,x,v,u,k,h,ne.symm⟩

theorem turn_formula (h : Displays F m s) (v : Valid s) (d : Turn s b t) :
    ∃ n, Displays F n t ∧ Formula F m n s b t := by
  cases d with
  | top win ok => exact top_formula h v win ok
  | @bottom u w u' win ok =>
    have valid : Valid (w,u) := ⟨v.2.nodup v.1,v.2.symm⟩
    obtain ⟨n,g,f⟩ := top_formula h.swap valid win (swapped ok)
    exact ⟨n,g.swap,⟨f.fixed,f.winner,f.gap,f.next⟩⟩

theorem path_formula {as : List Act} (h : Displays F m s) (v : Valid s) (p : Path s as t) :
    ∃ n, Displays F n t ∧ Transport F s m as t n := by
  induction p generalizing m with
  | nil => exact ⟨_,h,.nil h⟩
  | cons a _ ih =>
    obtain ⟨n,d,step⟩ := turn_formula h v a.1
    obtain ⟨k,e,tail⟩ := ih d (a.valid v)
    exact ⟨k,e,.cons h a step tail⟩

end Qwe.Rauzy.Diagram
