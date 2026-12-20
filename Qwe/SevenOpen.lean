import Qwe.PaperOrderIso
import Qwe.SevenPrepare
import Qwe.CycleDelete

/-! §9.2. Every intermediate set between the seven retained names and
the full set is a proper projection admitting the very same seven names.
This includes deletion of any one hidden name and opening any one of them. -/
namespace Qwe.Rauzy
open Promote Select Inversion
variable {s t u : State}

theorem Marked.Projects.embedding (p : Marked.Projects s t) (vs : Proper s) (vt : Proper t) :
    Emb t s id := by
  obtain ⟨_,_,_,_,m⟩ := p
  rw [←m.exactRows]
  exact Emb.expand vt (by rw [m.exactRows]; exact vs.1)

theorem Promote.Emb.factor (a : Emb t s id) (b : Emb u s id)
    (sub : names t.1 ⊆ names u.1) : Emb t u id :=
  ⟨fun _ _ e => e,fun m => sub m,b.x.symm.trans a.x,b.y.symm.trans a.y,
    fun m => (b.neg (sub m)).symm.trans (a.neg m),
    fun m n => (b.u (sub m) (sub n)).symm.trans (a.u m n),
    fun m n => (b.v (sub m) (sub n)).symm.trans (a.v m n)⟩

namespace Seven

theorem recover_Q (v : Proper s) (c : Clear s) (q : Marked.Q t) (a : Emb t s id) :
    ∃ r, Marked.Projects s r ∧ Marked.Q r ∧ (names r.1).Perm (names t.1) := by
  obtain ⟨r,pr,vr,perm,emb⟩ := pick v q.1.1.1
    (by rw [a.x]; exact x_mem q.1) (by rw [a.y]; exact y_mem q.1)
    (fun _ m => c.inside v _ (a.mem m))
  have toR := a.factor emb (fun _ m => perm.mem_iff.mpr m)
  have base := toR.base q.1 (base_of_Q q)
  have len : r.1.length = 7 := by simpa [names,q.2.1] using perm.length_eq
  have same := toR.bare_of_length q.1 vr (q.2.1.trans len.symm)
  have one := (bare_cycles q.1 vr same).symm.trans q.2.2.1
  exact ⟨r,pr,⟨vr,len,one,(visible_of_base vr base).projects vr.1 vr.2.1⟩,perm⟩

theorem intermediate (v : Proper s) (c : Clear s) (p : Marked.Projects s t) (q : Marked.Q t)
    {l : List Nat} (nd : l.Nodup) (inc : names t.1 ⊆ l) (sub : l ⊆ names s.1) :
    ∃ u r, Marked.Projects s u ∧ Proper u ∧ Clear u ∧ (names u.1).Perm l ∧
      Marked.Projects u r ∧ Marked.Q r ∧ (names r.1).Perm (names t.1) := by
  have a := p.embedding v q.1
  obtain ⟨u,pr,vu,perm,b⟩ := pick v nd (by rw [a.x]; exact inc (x_mem q.1))
    (by rw [a.y]; exact inc (y_mem q.1)) (fun _ m => c.inside v _ (sub m))
  have cu := b.pull_clear vu c
  obtain ⟨r,h⟩ := recover_Q vu cu q (a.factor b (fun _ m => perm.mem_iff.mpr (inc m)))
  exact ⟨u,r,pr,vu,cu,perm,h⟩

theorem remove_hidden (v : Proper s) (c : Clear s) (p : Marked.Projects s t)
    (q : Marked.Q t) {e : Nat} (m : e ∈ names s.1) (h : e ∉ names t.1) :
    ∃ u, Marked.Projects s u ∧ Proper u ∧ ClearBase u ∧
      (names s.1).Perm (e :: names u.1) ∧ u.1.length + 1 = s.1.length ∧
      (Marked.mu s = 6 → Marked.cycles s = Marked.cycles u + 1) := by
  have a := p.embedding v q.1
  have inc : names t.1 ⊆ (names s.1).erase e := by
    intro i mi
    exact (List.mem_erase_of_ne (fun eq : i = e => h (eq ▸ mi))).mpr (a.mem mi)
  obtain ⟨u,r,proj,w,cl,perm,pr,b,_⟩ := intermediate v c p q
    (v.1.1.erase e) inc List.erase_subset
  have whole := (List.perm_cons_erase m).trans (.cons e perm.symm)
  have size : u.1.length + 1 = s.1.length := by simpa [names] using whole.length_eq.symm
  have next : ClearBase u := ⟨cl,r,pr,b⟩
  refine ⟨u,proj,w,next,whole,size,?_⟩
  intro six
  have eq := (proj.tree v w six next.marked).2
  omega

theorem open_hidden (v : Proper s) (c : Clear s) (p : Marked.Projects s t)
    (q : Marked.Q t) {e : Nat} (m : e ∈ names s.1) (h : e ∉ names t.1) :
    ∃ u, Marked.Projects s u ∧ Proper u ∧ ClearBase u ∧
      (names u.1).Perm (e :: names t.1) ∧ u.1.length = 8 ∧
      (Marked.cycles u = 1 ∨ Marked.cycles u = 2) ∧
      (Marked.mu s = 6 → Marked.cycles u = 2) := by
  have a := p.embedding v q.1
  have sub : e :: names t.1 ⊆ names s.1 := by
    intro i mi
    rcases List.mem_cons.mp mi with rfl|mem
    · exact m
    · exact a.mem mem
  obtain ⟨u,r,proj,w,cl,perm,pr,b,_⟩ := intermediate v c p q
    (List.nodup_cons.mpr ⟨h,q.1.1.1⟩) (fun _ mi => List.mem_cons_of_mem _ mi) sub
  have size : u.1.length = 8 := by simpa [names,q.2.1] using perm.length_eq
  have next : ClearBase u := ⟨cl,r,pr,b⟩
  have le : Marked.cycles u + r.1.length ≤ Marked.cycles r + u.1.length := by
    obtain ⟨_,_,ht,hb,p⟩ := pr
    exact Deletion.cycle_bound w b.1 ht hb p.blank_restrict
  rw [size,b.2.1,b.2.2.1] at le
  have pos : 0 < Marked.cycles u := by
    obtain ⟨_,len,_⟩ := Marked.frame_ok w.1 w.2.1
    have nz : 0 < (Marked.frame u).points.length := by omega
    have mem := List.getElem_mem (l := (Marked.frame u).points) nz
    exact List.length_pos_of_mem (Marked.classes_mem _ mem)
  refine ⟨u,proj,w,next,perm,size,by omega,?_⟩
  intro six
  have val := (proj.tree v w six next.marked).1
  rw [Marked.mu_eq w.1 w.2.1,size] at val
  omega

/-- Before any exchanges, either side separately admits a one-name
reduction. Its choice does not yet depend on the other side. -/
theorem ClearBase.shrink (b : ClearBase s) (v : Proper s) (large : 7 < s.1.length) :
    ∃ u, Marked.Projects s u ∧ Proper u ∧ ClearBase u ∧ u.1.length + 1 = s.1.length ∧
      (Marked.mu s = 6 → Marked.cycles s = Marked.cycles u + 1) := by
  obtain ⟨t,p,q⟩ := b.base
  have spare : ∃ e ∈ names s.1, e ∉ names t.1 := by
    apply Classical.byContradiction
    intro no
    have le := v.1.1.length_le_of_subset (l₂ := names t.1)
      (fun i m => Classical.byContradiction fun h => no ⟨i,m,h⟩)
    simp [names,q.2.1] at le
    omega
  obtain ⟨e,m,h⟩ := spare
  obtain ⟨u,pr,w,cb,_,size,tree⟩ := remove_hidden v b.clear p q m h
  exact ⟨u,pr,w,cb,size,tree⟩

end Seven
end Qwe.Rauzy
