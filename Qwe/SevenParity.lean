import Qwe.SevenParityOrder

/-! Distinguishing the two seven-name representatives by parity.
Starting at the root, follow one top edge, one bottom edge and so on.
The resulting correspondence of directed gap labels changes the parity
of the top order and preserves that of the bottom order. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity

private theorem odd {a b c d e f g u v w x y z h : Nat}
    (ha : a = u) (hb : b = z) (hc : c = v) (hd : d = w) (he : e = y) (hf : f = x)
    (hg : g = h) (nd : [a,b,c,d,e,f,g].Nodup) :
    (inv [a,b,c,d,e,f,g] + inv [u,v,w,x,y,z,h]) % 2 = 1 := by
  subst_vars
  exact top_order nd

private theorem even {a b c d e f g u v w x y z h : Nat}
    (ha : a = u) (hb : b = x) (hc : c = w) (hd : d = z) (he : e = y) (hf : f = v)
    (hg : g = h) (nd : [a,b,c,d,e,f,g].Nodup) :
    (inv [a,b,c,d,e,f,g] + inv [u,v,w,x,y,z,h]) % 2 = 0 := by
  subst_vars
  exact bottom_order nd

private def p₀ : Local.Row := [7,-5,-6,-4,3,2,1]
private def p₁ : Local.Row := [7,-5,-6,4,-3,2,1]

variable {F : Frame} {m n : Place} {s t : State} {l r : Tag}

private theorem orders (a : Seen F m l r s p₀) (b : Seen F n l r t p₁)
    (nd : Parity.Unique l r s) :
    (inv (tags l s.1) + inv (tags l t.1)) % 2 = 1 ∧
    (inv (tags r s.2) + inv (tags r t.2)) % 2 = 0 := by
  obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,_⟩ := a.top
  obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,_⟩ := b.top
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,_⟩ := a.bot
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,_⟩ := b.bot
  have am : m 1 false = m 7 false := a.meet
  have bm : n 1 false = n 7 false := b.meet
  obtain ⟨h₁,t₇⟩ := u₇.rev.align v₇.rev rfl
  obtain ⟨h₂,b₁⟩ := d₁.align e₁ h₁
  obtain ⟨h₃,t₅⟩ := u₅.align v₅ h₂
  obtain ⟨h₄,b₃⟩ := d₃.align e₃ h₃
  obtain ⟨h₅,t₄⟩ := u₄.align v₃.rev h₄
  obtain ⟨h₆,b₂⟩ := d₂.align e₄.rev h₅
  obtain ⟨h₇,t₆⟩ := u₆.align v₄ h₆
  obtain ⟨h₈,b₆⟩ := d₆.rev.align e₂ (am.trans h₇)
  obtain ⟨h₉,t₂⟩ := u₂.align v₆ h₈
  obtain ⟨h₁₀,b₄⟩ := d₄.rev.align e₆.rev (h₉.trans bm.symm)
  obtain ⟨h₁₁,t₃⟩ := u₃.rev.align v₂ h₁₀
  obtain ⟨h₁₂,b₅⟩ := d₅.align e₅ h₁₁
  obtain ⟨h₁₃,t₁⟩ := u₁.rev.align v₁.rev h₁₂
  obtain ⟨_,b₇⟩ := d₇.align e₇ h₁₃
  obtain ⟨top,bot⟩ := nd
  rw [a.upper] at top
  rw [a.lower] at bot
  rw [a.upper,a.lower,b.upper,b.lower]
  exact ⟨odd t₁ t₂ t₃ t₄ t₅ t₆ t₇ top,even b₁ b₂ b₃ b₄ b₅ b₆ b₇ bot⟩

theorem different (reg : Regular F) (ds : Displays F m s) (dt : Displays F n t)
    (vs : Proper s) (vt : Proper t) (hl : Parity.Stable l) (hr : Parity.Stable r)
    (nd : Parity.Unique l r s)
    (a : Bare (Finite.state [7,-5,-6,-4,3,2,1]) s)
    (b : Bare (Finite.state [7,-5,-6,4,-3,2,1]) t) : I l r s ≠ I l r t := by
  obtain ⟨_,u⟩ := normalize (p := p₀) reg ds vs hl hr a
  obtain ⟨_,w⟩ := normalize (p := p₁) reg dt vt hl hr b
  obtain ⟨up,down⟩ := orders u w nd
  have eq : base (Finite.state p₀) = base (Finite.state p₁) := by decide
  rw [u.parity,w.parity,eq]
  omega

end Qwe.Rauzy.Seven
