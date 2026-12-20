import Qwe.CollectPlace

/-! §14.3, collecting the three reversed groups. Each of the two
five-name exchanges costs at most eight runs in either direction.
Both the common start and the other endpoint of Z are preserved. -/
namespace Qwe.Rauzy.Near
open Diagram
variable {s : State} {u v w : Row} {z : Bool} {m : Place} {F : Frame}

namespace Collect

theorem empty_first (p : Proper s) (h : blank s = groups z u v w) (pos : Plus u) :
    ∃ t l, Leg z 8 s t ∧ blank t = groups z [] l w := by
  cases u with
  | nil => exact ⟨_,_,(Leg.id _).mono (by decide),h⟩
  | cons x u =>
    obtain ⟨S,rfl,slots,free,_⟩ := decompose p.1 h (pos x List.mem_cons_self)
    exact ⟨_,_,preserve p.1 free slots,slots.out _⟩

theorem mirrored_plus (p : Proper s) (h : blank s = groups z [] v w) :
    ∃ t l n, Leg z 0 s.swap t ∧ blank t = groups z l n [] ∧ Plus l ∧ Plus n ∧
      (w = [] → l = []) := by
  obtain ⟨t,a,h⟩ := mirrored h
  obtain ⟨b,l,n,r,e,j,plus,k,_,u',w'⟩ := normalize_full (a.proper (flip p)) h
  rw [w' rfl] at j
  exact ⟨_,_,_,a.trans e,j,plus,k,fun p => u' (by rw [p]; rfl)⟩

theorem collect (p : Proper s) (h : blank s = groups z u v w) (pos : Plus u) :
    ∃ t l, Leg z 16 s t ∧ blank t = normal z l ∧ Plus l := by
  obtain ⟨t,m,one,r⟩ := empty_first p h pos
  have pt := one.proper p
  obtain ⟨a,l,n,ex,j,plus,_,_⟩ := mirrored_plus pt r
  have pa := ex.proper (flip pt)
  obtain ⟨b,m',two,k⟩ := empty_first pa j plus
  obtain ⟨c,l',n',ey,k',_,pn,empty⟩ := mirrored_plus (two.proper pa) k
  rw [empty rfl,groups_normal] at k'
  have g : Leg z 8 t c := (ex.trans two).swap.trans ey
  exact ⟨_,_,one.trans g,k',pn⟩

end Collect

theorem collect_groups (p : Proper s) (h : blank s = groups z u v w)
    (pu : ∀ x ∈ u, x.sign = false) (_pv : ∀ x ∈ v, x.sign = false) (_pw : ∀ x ∈ w, x.sign = false) :
    ∃ t l, Proper t ∧ blank t = normal z l ∧ (∀ x ∈ l, x.sign = false) ∧
      Cost 16 s t ∧ Cost 16 t s := by
  obtain ⟨t,l,e,normal,plus⟩ := Collect.collect p h pu
  exact ⟨_,_,e.proper p,normal,plus,e.go,e.back⟩

theorem collect_groups_pinned (p : Proper s) (h : blank s = groups z u v w)
    (pu : ∀ x ∈ u, x.sign = false) (_pv : ∀ x ∈ v, x.sign = false) (_pw : ∀ x ∈ w, x.sign = false)
    (d : Displays F m s) :
    ∃ t l n, Proper t ∧ blank t = normal z l ∧ (∀ x ∈ l, x.sign = false) ∧
      Cost 16 s t ∧ Cost 16 t s ∧ Displays F n t ∧
      initial m F.root s.1 = initial n F.root t.1 ∧ (z = true → n 1 true = m 1 true) := by
  obtain ⟨t,l,e,normal,plus⟩ := Collect.collect p h pu
  obtain ⟨n,disp,a,b⟩ := e.keep d
  exact ⟨_,_,_,e.proper p,normal,plus,e.go,e.back,disp,a,b⟩

end Qwe.Rauzy.Near
