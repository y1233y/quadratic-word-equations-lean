import Qwe.NearPivotWords

/-! Section 14.4. The two pivots move the common start along
one matching, and the finish of the optional singleton along the
other. The reversed labels identify the new endpoints uniquely. -/
namespace Qwe.Rauzy.Near
open Diagram

namespace Pivot
variable {s : State} {w : Words} {u : Row} {F : Frame} {m n : Place} {b : Bool}

private theorem cross {l r l' r' : Row} {x y : Cell} (idx : Indexed F)
    (reg : Regular F) (hn : (gaps m F.root (l ++ x::r)).Perm (F.row b))
    (hk : (gaps n F.root (l' ++ y::r')).Perm (F.row b))
    (h : y.gap = Signed.bar x.gap) :
    exit n y = partner (endpoints (F.row b)) (exit m x) ∧
    initial n F.root r' = partner (endpoints (F.row b)) (initial m F.root r) := by
  have e : (exit m x,initial m F.root r,x.gap) ∈ F.row b := by
    apply hn.mem_iff.mp
    rw [gaps_append]; exact List.mem_append_right _ List.mem_cons_self
  have f : (initial m F.root r,exit m x,y.gap) ∈ F.row b := by
    rw [h]; apply hn.mem_iff.mp
    rw [gaps_append]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have g : (exit n y,initial n F.root r',y.gap) ∈ F.row b := by
    apply hk.mem_iff.mp
    rw [gaps_append]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨p,q⟩ := idx.arc g f
  exact ⟨p.trans (Splice.partner_of_mem (reg.row_nodup _) e).symm,
    q.trans (Splice.partner_of_mem (reg.row_nodup _) f).symm⟩

theorem right_pins (idx : Indexed F) (r : Regular F)
    (d : Displays F m w.input) (e : Displays F n w.outR) :
    n 0 false = B F (m 0 false) ∧ n 1 true = T F (m 1 true) := by
  have bot : (gaps m F.root
      (([⟨4,false,w.f⟩,⟨1,false,w.g⟩,⟨2,true,w.h⟩] ++ w.v) ++
        [⟨3,true,w.j⟩,⟨0,false,w.k⟩])).Perm (F.row true) := by
    simpa [Frame.row,Words.input] using d.bottom
  have bot' : (gaps n F.root
      (([⟨4,false,w.f⟩,⟨1,false,w.h⟩] ++ w.v ++ [⟨2,true,w.g⟩]) ++
        [⟨3,true,Signed.bar w.j⟩,⟨0,false,w.k⟩])).Perm (F.row true) := by
    simpa [Frame.row,Words.outR] using e.bottom
  have top : (gaps m F.root ([⟨0,false,w.a⟩] ++ ⟨1,false,w.b⟩ :: ⟨2,false,w.c⟩ ::
      (w.u ++ [⟨3,false,w.d⟩,⟨4,false,w.e⟩]))).Perm (F.row false) := d.top
  have top' : (gaps n F.root ([⟨0,false,w.a⟩] ++ ⟨1,false,Signed.bar w.b⟩ :: ⟨2,false,w.d⟩ ::
      ⟨3,false,w.c⟩ :: (w.u ++ [⟨4,false,w.e⟩]))).Perm (F.row false) := e.top
  exact ⟨(cross idx r bot bot' rfl).2,(cross idx r top top' rfl).1⟩

theorem left_pins (idx : Indexed F) (r : Regular F)
    (d : Displays F m w.input) (e : Displays F n w.outL) :
    n 0 false = T F (m 0 false) ∧ n 1 true = B F (m 1 true) := by
  have top : (gaps m F.root
      (([⟨0,false,w.a⟩,⟨1,false,w.b⟩,⟨2,false,w.c⟩] ++ w.u) ++
        [⟨3,false,w.d⟩,⟨4,false,w.e⟩])).Perm (F.row false) := by
    simpa [Frame.row,Words.input] using d.top
  have top' : (gaps n F.root
      (([⟨0,false,w.a⟩,⟨1,false,w.c⟩] ++ w.u ++ [⟨2,false,w.b⟩]) ++
        [⟨3,false,Signed.bar w.d⟩,⟨4,false,w.e⟩])).Perm (F.row false) := by
    simpa [Frame.row,Words.outL] using e.top
  have bot : (gaps m F.root ([⟨4,false,w.f⟩] ++ ⟨1,false,w.g⟩ :: ⟨2,true,w.h⟩ ::
      (w.v ++ [⟨3,true,w.j⟩,⟨0,false,w.k⟩]))).Perm (F.row true) := d.bottom
  have bot' : (gaps n F.root ([⟨4,false,w.f⟩] ++ ⟨1,false,Signed.bar w.g⟩ :: ⟨2,true,w.j⟩ ::
      ⟨3,true,w.h⟩ :: (w.v ++ [⟨0,false,w.k⟩]))).Perm (F.row true) := e.bottom
  have meet : m 0 false = m 4 false := d.meet
  have endp : n 0 false = n 4 false := e.meet
  rw [meet,endp]
  exact ⟨(cross idx r top top' rfl).2,(cross idx r bot bot' rfl).1⟩

end Pivot

variable {s : State} {u : Row} {F : Frame} {m : Place}

theorem pivot_right (v : Proper s) (h : blank s = normal true u)
    (_pos : ∀ x ∈ u, x.sign = false) (idx : Indexed F) (r : Regular F) (d : Displays F m s) :
    ∃ t n, Proper t ∧ blank t = groups true [] [] u ∧ Cost 8 s t ∧ Cost 8 t s ∧
      Displays F n t ∧ n 0 false = B F (m 0 false) ∧ n 1 true = T F (m 1 true) := by
  obtain ⟨w,rfl,up,dn⟩ := Pivot.read h
  obtain ⟨go,back⟩ := Pivot.stepsR v.1
  obtain ⟨n,e⟩ := (go.displays v.1).mp ⟨m,d⟩
  exact ⟨_,_,Collect.proper v go back,by
    simp only [blank,Pivot.Words.outR,List.map_cons,List.map_append,List.map_nil,up,dn,groups]
    rfl,go,back,e,Pivot.right_pins idx r d e⟩

theorem pivot_left (v : Proper s) (h : blank s = normal true u)
    (_pos : ∀ x ∈ u, x.sign = false) (idx : Indexed F) (r : Regular F) (d : Displays F m s) :
    ∃ t n, Proper t ∧ blank t = groups true u [] [] ∧ Cost 8 s t ∧ Cost 8 t s ∧
      Displays F n t ∧ n 0 false = T F (m 0 false) ∧ n 1 true = B F (m 1 true) := by
  obtain ⟨w,rfl,up,dn⟩ := Pivot.read h
  obtain ⟨go,back⟩ := Pivot.stepsL v.1
  obtain ⟨n,e⟩ := (go.displays v.1).mp ⟨m,d⟩
  exact ⟨_,_,Collect.proper v go back,by
    simp only [blank,Pivot.Words.outL,List.map_cons,List.map_append,List.map_nil,up,dn,groups]
    rfl,go,back,e,Pivot.left_pins idx r d e⟩

end Qwe.Rauzy.Near
