import Qwe.RootMarker

/-! Renaming a state preserves each crossing test and every winner in a
shuffle interval. The events are recomputed in the new coordinates. -/
namespace Qwe.Rauzy

variable {s t u w : State} {k : Nat} {as : List Act} {a : Act} {f : Nat → Nat}

theorem Equivalent.cost (e : Equivalent s t) : Cost 0 s t :=
  ⟨[],s,.nil s,e,Nat.le_refl _⟩

theorem Cost.equiv (c : Cost k s t) (e : Equivalent s u) (g : Equivalent t w) :
    Cost k u w := by
  simpa using (e.symm.cost.trans c).trans g.cost

theorem Cost.congr (e : Equivalent s u) (g : Equivalent t w) :
    Cost k s t ↔ Cost k u w :=
  ⟨fun c => c.equiv e g, fun c => c.equiv e.symm g.symm⟩

theorem Equivalent.length (e : Equivalent s t) : s.1.length = t.1.length := by
  obtain ⟨_,_,_,_,rfl⟩ := e
  simp [rename]

theorem Equivalent.valid (e : Equivalent s t) (h : Valid s) : Valid t := by
  obtain ⟨_,d,hf,_,rfl⟩ := e
  exact h.rename hf d

theorem Equivalent.distinct (e : Equivalent s t) (h : Distinct s) : Distinct t := by
  obtain ⟨_,d,hf,_,rfl⟩ := e
  exact h.rename hf d

theorem Equivalent.irred (e : Equivalent s t) (h : Irred s) : Irred t := by
  have len := e.length
  intro k pos small common
  apply h k pos (len ▸ small)
  obtain ⟨f,d,_,_,rfl⟩ := e.symm
  simpa [rename,names_paint,List.map_take] using common.map f

theorem Equivalent.proper (e : Equivalent s t) (h : Proper s) : Proper t :=
  ⟨e.valid h.1,e.distinct h.2.1,e.irred h.2.2⟩

namespace Diagram

theorem CanContract.equiv {F : Frame} (h : CanContract F s) (e : Equivalent s t) :
    CanContract F t := by
  obtain ⟨m,d,ne⟩ := h
  obtain ⟨f,q,_,_,rfl⟩ := e.symm
  have ini (u : Row) : initial (pull m f q) F.root u = initial m F.root (u.map (paint f q)) := by
    cases u <;> rfl
  have row (u : Row) : gaps (pull m f q) F.root u = gaps m F.root (u.map (paint f q)) := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have ext : exit (pull m f q) x = exit m (paint f q x) := by
        simp only [exit,paint,pull]
        cases x.sign <;> cases q x.name <;> rfl
      rw [List.map_cons,gaps,gaps,ext,ini,ih]
      rfl
  exact ⟨pull m f q,⟨by rw [ini,ini]; exact d.meet,by rw [row]; exact d.top,
    by rw [row]; exact d.bottom⟩,by rw [ini]; exact ne⟩

end Diagram

namespace Shuffle

variable {M : Marker} {b : Bool}

theorem Across.rename (f : Nat → Nat) (d : Nat → Bool) :
    Across M (Rauzy.rename f d s) b ↔ Across M s b := by
  have eq : (if b then (Rauzy.rename f d s).1 else (Rauzy.rename f d s).2) =
      (if b then s.1 else s.2).map (paint f d) := by cases b <;> rfl
  unfold Across
  rw [eq]
  cases (if b then s.1 else s.2) <;> simp [paint]

theorem Before.rename (p : Before M s as t)
    (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    ∃ bs, Before M (Rauzy.rename f d s) bs (Rauzy.rename f d t) ∧
      bs.map Prod.fst = as.map Prod.fst := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons s t u a as h m _ ih =>
    obtain ⟨bs,q,eq⟩ := ih
    exact ⟨(a.1,event (Rauzy.rename f d s) a.1)::bs,
      .cons ((Across.rename f d).mpr h) ⟨m.1.rename hf d,rfl⟩ q,congrArg (List.cons _) eq⟩

theorem Interval.rename (p : Interval M s as a t)
    (hf : ∀ x y, f x = f y → x = y) (d : Nat → Bool) :
    ∃ bs b, Interval M (Rauzy.rename f d s) bs b (Rauzy.rename f d t) ∧
      bs.map Prod.fst = as.map Prod.fst ∧ b.1 = a.1 := by
  obtain ⟨z,before,stop,m⟩ := p
  obtain ⟨bs,q,eq⟩ := before.rename hf d
  exact ⟨bs,(a.1,event (Rauzy.rename f d z) a.1),
    ⟨_,q,fun h => stop ((Across.rename f d).mp h),m.1.rename hf d,rfl⟩,eq,rfl⟩

theorem Interval.equiv (p : Interval M s as a t) (e : Equivalent s u) :
    ∃ bs b w, Interval M u bs b w ∧ Equivalent t w ∧
      bs.map Prod.fst = as.map Prod.fst ∧ b.1 = a.1 := by
  obtain ⟨f,d,hf,sf,rfl⟩ := e
  obtain ⟨bs,b,q,eq,last⟩ := p.rename hf d
  exact ⟨bs,b,_,q,⟨f,d,hf,sf,rfl⟩,eq,last⟩

theorem Interval.cost_equiv (p : Interval M s as a t) (e : Equivalent s u)
    (g : Equivalent t w) (le : (as ++ [a]).length ≤ k) : Cost k u w :=
  ((Cost.of_path p.path).mono (Nat.le_trans (runs_le_length _) le)).equiv e g

open Diagram

theorem Interval.marker_cost {F : Frame} {m : Place}
    (p : Interval (marker F) s as a t) (idx : Indexed F) (d : Displays F m s)
    (reg : Regular F) (v : Valid s) (ds : Distinct s) (e : Equivalent s u)
    (g : Equivalent t w) : Cost s.1.length u w :=
  p.cost_equiv e g (interval_length idx d reg v ds p)

end Shuffle
end Qwe.Rauzy
