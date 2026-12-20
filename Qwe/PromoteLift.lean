import Qwe.PromoteProject
import Qwe.PromoteFinite
import Qwe.PromoteTail

/-! §10.3. Lift the small paths, with explicit bounds both on
runs and on ordinary moves of the original (unprojected) state. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

variable {s t u : State} {k l : Nat} {as : List Act}

def Travel (k : Nat) (s t : State) : Prop :=
  ∃ as, Path s as t ∧ runs as ≤ k ∧ as.length ≤ k * s.1.length

theorem Travel.refl (s : State) : Travel 0 s s := ⟨[],.nil _,by decide,by simp⟩

theorem Travel.length (a : Travel k s t) : s.1.length = t.1.length := by
  obtain ⟨_,p,_⟩ := a
  exact p.length

theorem Travel.cost (a : Travel k s t) : Cost k s t := by
  obtain ⟨_,p,n,_⟩ := a
  exact (Cost.of_path p).mono n

theorem Travel.mono (a : Travel k s t) (le : k ≤ l) : Travel l s t := by
  obtain ⟨_,p,n,b⟩ := a
  exact ⟨_,p,Nat.le_trans n le,Nat.le_trans b (Nat.mul_le_mul_right _ le)⟩

theorem Travel.trans (a : Travel k s t) (b : Travel l t u) : Travel (k+l) s u := by
  obtain ⟨as,p,n,m⟩ := a
  obtain ⟨bs,q,r,h⟩ := b
  refine ⟨_,p.append q,Nat.le_trans (runs_append_le as bs) (Nat.add_le_add n r),?_⟩
  rw [←p.length] at h
  rw [List.length_append,Nat.add_mul]
  exact Nat.add_le_add m h

theorem lifted (v : Proper s) (pr : Marked.Projects s t) (vt : Proper t)
    (p : Path t as u) (le : as.length ≤ k) (clear : Clear u) :
    ∃ w, Travel k s w ∧ Proper w ∧ tails w + tails t ≤ tails s ∧
      Proper u ∧ Emb u w id := by
  obtain ⟨_,d,_,_,m⟩ := pr
  have big : Valid (expandState d t) := by rw [m.exactRows]; exact v.1
  obtain ⟨bs,path,eq,_,bound⟩ := m.lift v.1 p
  have vu : Proper u := ⟨p.valid vt.1,p.distinct vt.2.1,
    clear_irred (p.valid vt.1) (p.distinct vt.2.1) clear⟩
  have ir := p.expand_irred vt.1 big (by rw [m.exactRows]; exact v.2.2) vu.2.2
  have dec := tails_lift vt big p clear
  rw [m.exactRows] at dec
  exact ⟨_,⟨bs,path,by rw [eq]; exact Nat.le_trans (runs_le_length as) le,
    Nat.le_trans bound (Nat.mul_le_mul_right _ le)⟩,
    ⟨path.valid v.1,path.distinct v.2.1,ir⟩,dec,vu,Emb.expand vu (path.valid v.1)⟩

private theorem apart {i e : Nat} (a : Arm s e) (b : Both s i) : e ≠ i := by
  rintro rfl
  rcases a.2 with ⟨_,n⟩ | ⟨n,_⟩
  · exact n b.2.2
  · exact n b.2.1

theorem five_nd {i j e : Nat} (v : Proper s) (p : Shape s i j)
    (m : Other s e) (ni : e ≠ i) (nj : e ≠ j) : [X s,Y s,i,j,e].Nodup := by
  change ([X s,Y s,i,j] ++ [e]).Nodup
  exact List.nodup_append.mpr ⟨p.nd v,by simp,by
    intro a ma b mb ne
    subst b
    simp only [List.mem_singleton] at mb
    subst a
    simp [m.2.1,m.2.2,ni,nj] at ma⟩

/-- A nonempty tail can be shortened on an irreducible five-name projection. -/
theorem arm_projection (v : Proper s) (b : Base s) (n : ¬ Clear s) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ t.1.length = 5 ∧ Base t ∧
      (∃ e, Arm t e) ∧ tails t ≠ 0 := by
  obtain ⟨i,j,p⟩ := b
  obtain ⟨e,a⟩ := arm_of_not_clear v n
  have nd := five_nd v p a.1 (apart a p.one) (apart a p.two)
  have inside : ∀ z ∈ [X s,Y s,i,j,e], Inside s z := by
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact ⟨x_mem v,fun o => o.1.2.1 rfl⟩
    · exact ⟨y_mem v,fun o => o.1.2.2 rfl⟩
    · exact inside_both p.one
    · exact inside_both p.two
    · exact inside_arm a
  obtain ⟨t,pr,vt,perm,emb⟩ := p.pick v nd (by simp) (by simp) (by simp) (by simp) inside
  have sh := emb.pull vt p (perm.mem_iff.mpr (by simp)) (perm.mem_iff.mpr (by simp))
  have arm := emb.pull_arm vt (perm.mem_iff.mpr (by simp)) a
  have nz : tails t ≠ 0 := by
    intro z
    have c := (zero_iff_clear vt).mp z
    have left : Left t e := Nat.lt_of_le_of_ne (c.1 e arm.1.1)
      (u_ne arm.1.1 (y_mem vt) arm.1.2.2)
    have right : Right t e := Nat.lt_of_le_of_ne (c.2 e arm.1.1)
      (v_ne vt arm.1.1 (x_mem vt) arm.1.2.1)
    exact arm.2.elim (fun h => h.2 right) (fun h => h.1 left)
  exact ⟨t,pr,vt,by simpa [names] using perm.length_eq,⟨_,_,sh⟩,⟨e,arm⟩,nz⟩

theorem step (v : Proper s) (b : Base s) (n : ¬ Clear s) :
    ∃ w, Travel 10 s w ∧ Proper w ∧ Base w ∧ tails w < tails s := by
  obtain ⟨t,pr,vt,len,base,arm,nz⟩ := arm_projection v b n
  obtain ⟨_,_,path,le,cl,done⟩ := case5 vt len base arm
  obtain ⟨w,go,vw,dec,vu,lift⟩ := lifted v pr vt path le cl
  exact ⟨w,go,vw,lift.base vu done,by omega⟩

theorem clear_tails {s : State} (v : Proper s) (b : Base s) :
    ∃ t, Travel (10 * tails s) s t ∧ Proper t ∧ Clear t ∧ Base t := by
  by_cases c : Clear s
  · exact ⟨s,(Travel.refl _).mono (Nat.zero_le _),v,c,b⟩
  obtain ⟨w,go,vw,bw,lt⟩ := step v b c
  obtain ⟨t,more,vt,ct,bt⟩ := clear_tails vw bw
  exact ⟨t,(go.trans more).mono (by omega),vt,ct,bt⟩
termination_by tails s

end Qwe.Rauzy.Promote
