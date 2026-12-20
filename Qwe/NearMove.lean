import Qwe.NearMobile
import Qwe.NearPivot
import Qwe.CollectGroups

/-! Follow an incident edge at one of the two marked points by an
eight-move exchange and a collection of the resulting groups. -/
namespace Qwe.Rauzy.Near
open Diagram
variable {s t : State} {F : Frame} {m n : Place} {u v w : Row} {b : Bool} {p : Point}

private theorem assemble (a : Proper s) (f : Cost 8 s t) (g : Cost 8 t s)
    (h : blank t = groups true u v w) (plus : ∀ x ∈ u, x.sign = false)
    (d : Displays F n t) (eq : pin n b = p) :
    ∃ t' n' l, Proper t' ∧ blank t' = normal true l ∧ (∀ x ∈ l, x.sign = false) ∧
      Displays F n' t' ∧ pin n' b = p ∧ Cost 24 s t' ∧ Cost 24 t' s := by
  have vt := Collect.proper a f g
  obtain ⟨t',l,e,ht,ok⟩ := Collect.collect vt h plus
  obtain ⟨n',dt,ini,fix⟩ := e.keep d
  have same : pin n' b = pin n b := by
    cases b
    · have front : initial n F.root t.1 = n 0 false := by
        have k : initial n F.root t.1 = initial n F.root (t.1.map blankCell) := by
          cases t.1 <;> rfl
        rw [k,show t.1.map blankCell = _ from congrArg Prod.fst h]
        rfl
      exact (normal_start ht n' F.root).1.symm.trans (ini.symm.trans front)
    · exact fix rfl
  exact ⟨_,_,_,e.proper vt,ht,ok,dt,same.trans eq,f.trans e.go,e.back.trans g⟩

theorem mobile (r : Regular F) (idx : Indexed F) : Mobile F := by
  intro s m u a h pos d b j
  by_cases e : b = j
  · obtain ⟨t,n,_,g,f,q,dt,first,second⟩ := pivot_left a h pos idx r d
    apply assemble a f q g pos dt
    subst j
    cases b
    · exact first
    · exact second
  · obtain ⟨t,n,_,g,f,q,dt,first,second⟩ := pivot_right a h pos idx r d
    apply assemble a f q g (by simp) dt
    cases b <;> cases j
    · contradiction
    · exact first
    · exact second
    · contradiction

end Qwe.Rauzy.Near
