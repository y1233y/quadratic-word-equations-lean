import Qwe.EquivalentExpand
import Qwe.SmallSize

/-! §9.5. Count moves on the bounded projections, before restoring
any omitted pairs. A subsequent expansion acts on the entire block,
including intermediate sign changes and expanded directed gaps. -/
namespace Qwe.Rauzy.Seven
namespace Restore

private def splice (l : Contents) (i : Nat) (b : Bool) (r : Contents) : Contents :=
  ⟨l.first,l.hidden ++ ⟨i,b,r.first⟩ :: r.hidden⟩

private theorem reverse (l r : Contents) (i : Nat) (b : Bool) :
    (splice l i b r).rev = splice r.rev i (!b) l.rev := by
  obtain ⟨g,xs⟩ := l
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    specialize ih x.gap
    simp only [Contents.rev,splice,List.cons_append,Contents.invert] at ih ⊢
    rw [ih]
    simp only [List.append_assoc,List.cons_append]

variable (f : Nat → Nat) (δ : Nat → Bool) (d : Expansion)

private def insert (c : Contents) : Contents :=
  ⟨(d.fill c.first).first,
    (d.fill c.first).hidden ++ expandRow d (c.hidden.map (paint f δ))⟩

private theorem splice_insert (l r : Contents) (i : Nat) (b : Bool) :
    insert f δ d (splice l i b r) =
      splice (insert f δ d l) (f i) (b != δ i) (insert f δ d r) := by
  simp [insert,splice,List.append_assoc,enlarge,paint]

private theorem insert_rev (z : Contents) : insert f δ d z.rev = (insert f δ d z).rev := by
  obtain ⟨g,xs⟩ := z
  induction xs generalizing g with
  | nil =>
    have simple (g) : insert f δ d ⟨g,[]⟩ = d.fill g := by simp [insert,expandRow]
    change insert f δ d ⟨Signed.bar g,[]⟩ = _
    rw [simple,simple,d.reverse]
  | cons x xs ih =>
    change insert f δ d (splice ⟨g,[]⟩ x.name x.sign ⟨x.gap,xs⟩).rev =
      (insert f δ d (splice ⟨g,[]⟩ x.name x.sign ⟨x.gap,xs⟩)).rev
    have base : insert f δ d (Contents.rev ⟨g,[]⟩) = (insert f δ d ⟨g,[]⟩).rev := by
      simp [insert,expandRow,Contents.rev,Contents.invert,d.reverse]
    have neg : ((!x.sign) != δ x.name) = !(x.sign != δ x.name) := by
      cases x.sign <;> cases δ x.name <;> rfl
    rw [reverse,splice_insert,splice_insert,reverse,ih,base,neg]

/-- Restore an inner and an outer collection of omitted pairs at once. -/
def combine (a : Expansion) : Expansion where
  fill g := insert f δ d (a.fill g)
  reverse g := by rw [a.reverse,insert_rev]

theorem together (a : Expansion) (s : State) :
    expandState (combine f δ d a) (rename f δ s) =
      expandState d (rename f δ (expandState a s)) := by
  have row (xs : Row) : expandRow (combine f δ d a) (xs.map (paint f δ)) =
      expandRow d ((expandRow a xs).map (paint f δ)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,expandRow_cons,expandRow_cons a,List.map_append,expandRow_append,ih]
      simp [enlarge,paint,combine,insert]
  exact Prod.ext (row _) (row _)

def identity : Expansion where
  fill g := ⟨g,[]⟩
  reverse _ := rfl

theorem unchanged (s : State) :
    expandState identity (rename id (fun _ => false) s) = s := by
  have row (xs : Row) : expandRow identity (xs.map (paint id (fun _ => false))) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,expandRow_cons,ih]; simp [paint,enlarge,identity]
  exact Prod.ext (row _) (row _)

end Restore

/-- A bound on the number of projected moves. The path must work after
any further common expansion and signed relabelling of the retained names. -/
def LiftBound (k : Nat) (s t : State) : Prop :=
  ∃ u, Equivalent u t ∧
    ∀ (f : Nat → Nat) (δ : Nat → Bool) (d : Expansion), (∀ i j, f i = f j → i = j) →
      Valid (expandState d (rename f δ s)) →
      ∃ as, Path (expandState d (rename f δ s)) as (expandState d (rename f δ u)) ∧
        runs as ≤ k ∧ as.length ≤ k * (expandState d (rename f δ s)).1.length

namespace LiftBound
variable {s t u : State} {a : Expansion} {i j k n : Nat} {as : List Act}

theorem short (p : Path s as u) (e : Equivalent u t) (le : as.length ≤ k) :
    LiftBound k s t := by
  refine ⟨u,e,?_⟩
  intro f δ d hf v
  obtain ⟨bs,w,h⟩ := p.transport hf δ
  obtain ⟨_,q,r,_,b⟩ := w.lift d v
  have len : bs.length ≤ k := by
    have l := congrArg List.length h
    simp only [List.length_map] at l
    rwa [l]
  exact ⟨_,q,r ▸ Nat.le_trans (runs_le_length _) len,
    Nat.le_trans b (Nat.mul_le_mul_right _ len)⟩

theorem small (v : Valid s) (h : s.1.length ≤ n) (c : Cost k s t) :
    LiftBound (SmallSize.bound n) s t := by
  obtain ⟨_,_,p,e,_⟩ := c
  obtain ⟨_,q,le⟩ := SmallSize.shorten v p
  exact short q e (Nat.le_trans le (SmallSize.bound_mono h))

theorem zero (e : Equivalent s t) : LiftBound 0 s t := short (.nil _) e (Nat.le_refl _)

theorem mono (p : LiftBound i s t) (le : i ≤ j) : LiftBound j s t := by
  obtain ⟨u,e,h⟩ := p
  refine ⟨u,e,fun f δ d hf v => ?_⟩
  obtain ⟨_,q,a,b⟩ := h f δ d hf v
  exact ⟨_,q,Nat.le_trans a le,Nat.le_trans b (Nat.mul_le_mul_right _ le)⟩

theorem trans (p : LiftBound i s t) (q : LiftBound j t u) : LiftBound (i+j) s u := by
  obtain ⟨z,e,h⟩ := p
  obtain ⟨w,r,b⟩ := q
  obtain ⟨g,ε,hg,sg,rfl⟩ := e.symm
  have a : Equivalent w (rename g ε w) := ⟨_,_,hg,sg,rfl⟩
  refine ⟨_,a.symm.trans r,fun f δ d hf v => ?_⟩
  obtain ⟨_,x,rx,lx⟩ := h f δ d hf v
  have next := b (f ∘ g) (fun k => ε k != δ (g k)) d (fun k l eq => hg k l (hf _ _ eq))
  rw [←rename_comp,←rename_comp] at next
  obtain ⟨_,y,ry,ly⟩ := next (x.valid v)
  rw [←x.length] at ly
  refine ⟨_,x.append y,Nat.le_trans (runs_append_le ..) (Nat.add_le_add rx ry),?_⟩
  rw [List.length_append,Nat.add_mul]
  exact Nat.add_le_add lx ly

theorem expand (p : LiftBound k s t) (v : Valid s) (big : Valid (expandState a s))
    (endOk : Valid (expandState a t)) : LiftBound k (expandState a s) (expandState a t) := by
  obtain ⟨u,e,h⟩ := p
  have path := h id (fun _ => false) Restore.identity (fun _ _ eq => eq)
  rw [Restore.unchanged,Restore.unchanged] at path
  obtain ⟨_,w,_⟩ := path v
  obtain ⟨_,up,_⟩ := w.lift a big
  refine ⟨_,e.expand (w.valid v) (up.valid big) endOk,fun f δ d hf => ?_⟩
  have all := h f δ (Restore.combine f δ d a) hf
  rwa [Restore.together,Restore.together] at all

theorem realise (p : LiftBound k s t) (v : Valid s) :
    ∃ as u, Path s as u ∧ Equivalent u t ∧ runs as ≤ k ∧ as.length ≤ k * s.1.length := by
  obtain ⟨u,e,h⟩ := p
  have path := h id (fun _ => false) Restore.identity (fun _ _ eq => eq)
  rw [Restore.unchanged,Restore.unchanged] at path
  obtain ⟨_,w,j,b⟩ := path v
  exact ⟨_,_,w,e,j,b⟩

theorem cost (p : LiftBound k s t) (v : Valid s) : Cost k s t := by
  obtain ⟨_,_,w,e,le,_⟩ := p.realise v
  exact ⟨_,_,w,e,le⟩

end LiftBound
end Qwe.Rauzy.Seven
