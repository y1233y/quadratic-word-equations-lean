import Qwe.PaperOrderIso
import Qwe.PaperDiagramCount
import Qwe.PaperLiteral
import Qwe.LiftParity
import Qwe.InvColorFull
import Qwe.PromoteExpand
import Qwe.FiniteInput

/-! Visit a seven-name state while retaining the expansion table and
the auxiliary labels of the projection. The return is a path to the
original pair with its original gap words. -/
namespace Qwe.Rauzy.Seven
open Parity

def Opened (s : State) :=
  ∃ w d, Marked.Q w ∧ Slots w.1 ∧ Slots w.2 ∧ Unique slotTag slotTag w ∧
    expandState d w = s

theorem slot_stable : Parity.Stable slotTag := by
  intro g
  cases g with
  | nil => rfl
  | cons x r =>
    cases r with
    | nil =>
      rcases x with ⟨_ | _,b⟩ <;> rfl
    | cons y r =>
      have h : 2 ≤ (Signed.bar (x::y::r)).length := by simp
      generalize Signed.bar (x::y::r) = t at h ⊢
      cases t with
      | nil => contradiction
      | cons z t =>
        cases t with
        | nil => contradiction
        | cons => rcases z with ⟨_ | _,_⟩ <;> rcases x with ⟨_ | _,_⟩ <;> rfl

variable {s t : State} {as : List Act}

theorem slots_path (p : Path s as t) (h : Slots s.1 ∧ Slots s.2) :
    Slots t.1 ∧ Slots t.2 := by
  let Slot (g : Signed.Row) := ∃ i b, g = [(.con i,b)]
  have forward (g : Signed.Row) : Slot g → Slot (Signed.bar g) := by
    rintro ⟨i,b,rfl⟩
    exact ⟨i,!b,rfl⟩
  have stable (g : Signed.Row) : Slot (Signed.bar g) ↔ Slot g :=
    ⟨fun a => by simpa only [Signed.bar_bar] using forward _ a,forward g⟩
  exact (p.gaps Slot stable).mp h

theorem visit (v : Proper s) (seven : Marked.seven s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Opened t ∧
      runs as ≤ SmallSize.bound 7 ∧ runs bs ≤ SmallSize.bound 7 := by
  obtain ⟨z,w,r,as,bs,⟨_,d,_,_,model⟩,len,p,q,t,hb⟩ := seven
  have labels := slots_path p model.slots
  have unique := p.unique slot_stable slot_stable model.unique_slots
  obtain ⟨_,ret⟩ := Paper.literal_return (p.append t) model.valid model.distinct hb
  obtain ⟨ps,toW,b1⟩ := SmallSize.shorten model.valid p
  obtain ⟨qs,toZ,b2⟩ := SmallSize.shorten (p.valid model.valid) (t.append ret)
  rw [len] at b1
  rw [←p.length,len] at b2
  obtain ⟨us,out,eu,_,_⟩ := model.lift v.1 toW
  obtain ⟨vs,back,ev,_,_⟩ := toZ.lift d (out.valid v.1)
  rw [model.exactRows] at back
  have proper : Proper (expandState d w) :=
    ⟨out.valid v.1,out.distinct v.2.1,back.irred (out.valid v.1) v.2.2⟩
  refine ⟨_,us,vs,out,back,proper,⟨w,d,q,labels.1,labels.2,unique,rfl⟩,?_,?_⟩
  · rw [eu]; exact Nat.le_trans (runs_le_length _) b1
  · rw [ev]; exact Nat.le_trans (runs_le_length _) b2

theorem at_seven (v : Proper s) (e : Opened s) (n : s.1.length = 7) : Marked.Q s := by
  obtain ⟨w,d,⟨vw,len,one,proj⟩,_,_,_,rfl⟩ := e
  refine ⟨v,n,?_,?_⟩
  · have emb := Promote.Emb.expand vw v.1
    have same := emb.bare_of_length vw v (len.trans n.symm)
    exact (bare_cycles vw v same).symm.trans one
  · obtain ⟨u,⟨k,_,top,bot,m⟩,bare⟩ := proj
    have visible : VisibleP w := by
      refine ⟨k,top,bot,?_⟩
      rw [Bare,m.blank_restrict]
      exact bare
    exact (visible.expand vw.1 v.1).projects v.1 v.2.1

end Qwe.Rauzy.Seven
