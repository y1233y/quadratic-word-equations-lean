import Qwe.ShuffleUnique

/-! The elementary moves before the last crossing. A true letter
records a bottom win, so the removed link comes from the top. -/
namespace Qwe.Rauzy.Shuffle

inductive Mix : Links → Links → List Bool → Links → Prop where
  | nil : Mix [] [] [] []
  | top {p q d : Links} {bs : List Bool} {a : Link} :
      Mix p q bs d → Mix (a::p) q (true::bs) (a::d)
  | bottom {p q d : Links} {bs : List Bool} {a : Link} :
      Mix p q bs d → Mix p (a::q) (false::bs) (a::d)

variable {l : Layout} {p q d e r s : Links} {bs : List Bool} {a : Link}

theorem Mix.length (h : Mix p q bs d) : bs.length = p.length + q.length ∧ d.length = bs.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | top _ ih | bottom _ ih => simp only [List.length_cons]; omega

theorem Mix.perm (h : Mix p q bs d) : d.Perm (p ++ q) := by
  induction h with
  | nil => exact .nil
  | top _ ih => exact .cons _ ih
  | bottom _ ih => exact (List.Perm.cons _ ih).trans List.perm_middle.symm

abbrev Marker := Bool → Signed.Row → Prop

def Marked (M : Marker) (p : Links) := ∀ a ∈ p, M false a.top ∧ M true a.bottom

structure Good (M : Marker) (l : Layout) (p q : Links) : Prop where
  top : Marked M p
  bottom : Marked M q
  stopTop : ¬ M false l.x.tail.gap
  stopBottom : ¬ M true l.y.tail.gap

/-- Whether the gap after the losing head of this step is a marker. -/
def Across (M : Marker) (s : State) (b : Bool) :=
  ∃ h t, (if b then s.1 else s.2) = h::t ∧ M (!b) h.gap

inductive Before (M : Marker) : State → List Act → State → Prop where
  | nil (s : State) : Before M s [] s
  | cons {s t u : State} {a : Act} {as : List Act} :
      Across M s a.1 → Move s a t → Before M t as u → Before M s (a::as) u

variable {M : Marker} {u v t : State} {as : List Act}

theorem Before.path (h : Before M u as t) : Path u as t := by
  induction h with
  | nil => exact .nil _
  | cons _ m _ ih => exact .cons m ih

theorem Good.top_tail (g : Good M l (a::p) q) : Good M l p q :=
  {g with top := fun x h => g.top x (List.mem_cons_of_mem _ h)}

theorem Good.bottom_tail (g : Good M l p (a::q)) : Good M l p q :=
  {g with bottom := fun x h => g.bottom x (List.mem_cons_of_mem _ h)}

theorem top_iff (g : Good M l p q) :
    Across M (l.read d p q) true ↔ p ≠ [] := by
  cases p with
  | nil =>
    constructor
    · rintro ⟨h,t,eq,m⟩
      have e : l.x.tail = h := (List.cons.inj eq).1
      subst h; exact False.elim (g.stopTop m)
    · simp
  | cons a p =>
    exact ⟨by simp,fun _ => ⟨project false a,_,rfl,(g.top _ List.mem_cons_self).1⟩⟩

theorem bottom_iff (g : Good M l p q) :
    Across M (l.read d p q) false ↔ q ≠ [] := by
  cases q with
  | nil =>
    constructor
    · rintro ⟨h,t,eq,m⟩
      have e : l.y.tail = h := (List.cons.inj eq).1
      subst h; exact False.elim (g.stopBottom m)
    · simp
  | cons a q =>
    exact ⟨by simp,fun _ => ⟨project true a,_,rfl,(g.bottom _ List.mem_cons_self).2⟩⟩

theorem Mix.realize (mix : Mix p q bs d) (g : Good M l (p++r) (q++s))
    (v : Valid (l.read e (p++r) (q++s))) :
    ∃ as, Before M (l.read e (p++r) (q++s)) as (l.read (e++d) r s) ∧
      as.map Prod.fst = bs := by
  induction mix generalizing e with
  | nil => simp; exact .nil _
  | top _ ih =>
    have m := from_top v
    obtain ⟨as,t,eq⟩ := ih g.top_tail (m.valid v)
    simp only [List.append_assoc,List.singleton_append] at t
    exact ⟨_,.cons ((top_iff g).mpr (by simp)) m t,congrArg (List.cons _) eq⟩
  | bottom _ ih =>
    have m := from_bottom v
    obtain ⟨as,t,eq⟩ := ih g.bottom_tail (m.valid v)
    simp only [List.append_assoc,List.singleton_append] at t
    exact ⟨_,.cons ((bottom_iff g).mpr (by simp)) m t,congrArg (List.cons _) eq⟩

theorem Before.decode (h : Before M (l.read e p q) as t) (g : Good M l p q)
    (v : Valid (l.read e p q)) :
    ∃ i j r s d, p = i ++ r ∧ q = j ++ s ∧ Mix i j (as.map Prod.fst) d ∧
      t = l.read (e ++ d) r s ∧ Good M l r s := by
  generalize he : l.read e p q = u at h
  induction h generalizing e p q with
  | nil z =>
    subst z
    exact ⟨[],[],p,q,[],rfl,rfl,.nil,by simp,g⟩
  | @cons u w t a as cross m _ ih =>
    subst u
    have turn := m.1
    cases eq : a.1 with
    | true =>
      rw [eq] at turn cross
      obtain ⟨x,p,rfl⟩ := List.exists_cons_of_ne_nil ((top_iff g).mp cross)
      have m' := from_top v
      have ee := turn_same v m'.1 turn
      obtain ⟨i,j,r,s,d,rfl,rfl,mix,last,z⟩ := ih g.top_tail (m'.valid v) ee
      refine ⟨x::i,j,r,s,x::d,rfl,rfl,?_,?_,z⟩
      · rw [List.map_cons,eq]
        exact .top mix
      · simpa using last
    | false =>
      rw [eq] at turn cross
      obtain ⟨x,q,rfl⟩ := List.exists_cons_of_ne_nil ((bottom_iff g).mp cross)
      have m' := from_bottom v
      have ee := turn_same v m'.1 turn
      obtain ⟨i,j,r,s,d,rfl,rfl,mix,last,z⟩ := ih g.bottom_tail (m'.valid v) ee
      refine ⟨i,x::j,r,s,x::d,rfl,rfl,?_,?_,z⟩
      · rw [List.map_cons,eq]
        exact .bottom mix
      · simpa using last

end Qwe.Rauzy.Shuffle
