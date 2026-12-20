import Qwe.FiniteMove
import Qwe.FiniteVisible
import Qwe.Entry

/-! The signed-integer certificates of Appendix A.3 give paths of
ordinary moves even after changing the variable names, reference
signs and gap words. A projection of a larger pair can use the
same paths by lifting. -/
namespace Qwe.Rauzy.Finite

variable {p q : Local.Row} {s t : State} {k n : Nat}

/-- In each normalized move, the new numbering is relative to the new
top row. We carry its interpretation forward at each step. -/
theorem realize (h : Local.Path p k q) (ok : Valid (state p)) (e : Bare (state p) s) :
    ∃ as t, Path s as t ∧ as.length = k ∧ Bare (state q) t := by
  induction h generalizing s with
  | stop => exact ⟨[],s,.nil _,rfl,e⟩
  | @step p q r b d m _ ih =>
    obtain ⟨u,mv,eq⟩ := turn ok m
    have first : Path (state p) [step (state p) b] u := .cons mv (.nil _)
    obtain ⟨w,bs,path,len,be⟩ := Round.replay first ok (e.valid ok) e
    have next : Bare (state q) w := Equivalent.trans eq.symm.bare be
    obtain ⟨cs,t,tail,n,z⟩ := ih (eq.valid (mv.valid ok)) next
    have one : bs.length = 1 := by simpa using congrArg List.length len
    exact ⟨_,t,path.append tail,by rw [List.length_append,one,n,Nat.add_comm],z⟩

/-- The endpoint of a certificate has an actual projection onto P,
with both heads retained and irreducibility in the ordinary model. -/
theorem entry_normalized (lo : 4 ≤ n) (hi : n ≤ 6)
    (hp : (p.map Int.natAbs).Perm (Local.indices n))
    (hb : p.headD 0 < 0) (ht : ∀ x ∈ p, x.natAbs = 1 → x < 0)
    (hirr : Local.irreducible p = true)
    (h : ¬Entry.ConditionA p ∨ Entry.extraCases p = true)
    (e : Bare (state p) s) :
    ∃ as t, Path s as t ∧ as.length ≤ Entry.cap n ∧ Irred t ∧ VisibleP t := by
  obtain ⟨q,d,l,le,_,path,len,iq,proj⟩ :=
    Entry.entryWitness lo hi hp hb ht hirr h
  have v := valid hp
  obtain ⟨as,t,r,sz,eq⟩ := realize path v e
  have vq := Bare.valid (s := t) (t := state q) (Equivalent.symm eq) (r.valid (e.valid v))
  exact ⟨as,t,r,sz ▸ le,eq.irred (irred iq),(visible vq (by omega) proj).bare eq⟩

/-- The projection needs both original heads. No restrictions are
placed on the signs or the number of omitted variables. -/
theorem lift_to_four {as : List Act} {u : State}
    (v : Proper s) (proj : Marked.Projects s t)
    (p : Path t as u) (i : Irred u) (mark : VisibleP u) :
    ∃ bs w, Path s bs w ∧ runs bs ≤ as.length ∧ bs.length ≤ as.length * s.1.length ∧
      Proper w ∧ VisibleP w ∧ Marked.four w := by
  obtain ⟨_,d,_,_,model⟩ := proj
  obtain ⟨bs,path,same,_,le⟩ := model.lift v.1 p
  have vw := path.valid v.1
  have dw := path.distinct v.2.1
  have iw := p.expand_irred (d := d) model.valid
    (by rw [model.exactRows]; exact v.1) (by rw [model.exactRows]; exact v.2.2) i
  have target := mark.expand (p.valid model.valid) vw
  exact ⟨bs,_,path,same ▸ runs_le_length as,le,⟨vw,dw,iw⟩,target,target.four vw dw⟩

def Found (s : State) (k : Nat) : Prop :=
  ∃ bs w, Path s bs w ∧ runs bs ≤ k ∧ bs.length ≤ k * s.1.length ∧
      Proper w ∧ VisibleP w ∧ Marked.four w

theorem entry_lift (v : Proper s) (proj : Marked.Projects s t)
    (lo : 4 ≤ n) (hi : n ≤ 6)
    (hp : (p.map Int.natAbs).Perm (Local.indices n))
    (hb : p.headD 0 < 0) (ht : ∀ x ∈ p, x.natAbs = 1 → x < 0)
    (hirr : Local.irreducible p = true)
    (h : ¬Entry.ConditionA p ∨ Entry.extraCases p = true)
    (e : Bare (state p) t) : Found s (Entry.cap n) := by
  obtain ⟨_,_,path,le,i,mark⟩ := entry_normalized lo hi hp hb ht hirr h e
  obtain ⟨bs,w,r,ra,lb,ok⟩ := lift_to_four v proj path i mark
  exact ⟨bs,w,r,Nat.le_trans ra le,Nat.le_trans lb (Nat.mul_le_mul_right _ le),ok⟩

end Qwe.Rauzy.Finite
