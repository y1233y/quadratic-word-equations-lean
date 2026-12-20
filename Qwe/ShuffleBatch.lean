import Qwe.Shuffle
import Qwe.MarkerTrace

/-! Decoding marker transfers from an interleaving. A prefix of the destination
has already been read. At a top loss, pop the next marker from the source and
insert it after that prefix. At a bottom loss, advance the prefix. -/
namespace Qwe.Rauzy.Shuffle
open Chains
open Markers (Lists Token setL put Slot Shift Dart Batch)
variable {A B : Lists} {x y : Cell} {u v : Markers.Word} {a : Token}

private theorem orient_twice (e : Bool) (w : Markers.Word) :
    orient e (orient e w) = w := by
  cases e <;> simp [orient]

private theorem orient_slot (e : Bool) (u v : Markers.Word) (a : Token) :
    Slot (orient e (u ++ v)) (a.1,a.2 ^^ e) (orient e (u ++ a::v)) := by
  cases e
  · exact ⟨u,v,rfl,by simp [orient]⟩
  · exact ⟨Signed.bar v,Signed.bar u,by simp [orient],by simp [orient,Signed.bar]⟩

private theorem orient_put (e : Bool) (a : Token) (u : Markers.Word) :
    Markers.put e (a.1,a.2 ^^ e) (orient e u) = orient e (a::u) := by
  cases e <;> simp [orient,Markers.put,Signed.bar]

private theorem pop {E : Markers.Graph} {w : Markers.Word}
    (dart : E x.name x.sign y.name y.sign) (diff : x.name ≠ y.name)
    (hx : orient x.sign (A x.name) = a::w)
    (hy : orient y.sign (A y.name) = u ++ v) :
    ∃ B, Shift E A B ∧ orient x.sign (B x.name) = w ∧
      orient y.sign (B y.name) = u ++ a::v ∧
      ∀ i, i ≠ x.name → i ≠ y.name → A i = B i := by
  let C := setL A x.name (orient x.sign w)
  have src : setL C x.name (Markers.put x.sign (a.1,a.2 ^^ x.sign) (C x.name)) = A := by
    simp only [C,Markers.setL_same,orient_put,←hx,orient_twice,Markers.setL_over,Markers.setL_old]
  have dst : Slot (C y.name) (a.1,a.2 ^^ y.sign) (orient y.sign (u ++ a::v)) := by
    have eq := orient_slot y.sign u v a
    rw [←hy,orient_twice] at eq
    simpa [C,diff.symm] using eq
  have transfer := Shift.one (B := C) (a := a.2 ^^ x.sign) dart
    (by simp) dst
  rw [src] at transfer
  refine ⟨_,transfer,?_,?_,?_⟩
  · simp [C,diff,orient_twice]
  · simp [orient_twice]
  · intro i p q; simp [C,p,q]

variable (top bottom : Nat → Signed.Row) {p q r d : Links} {bs : List Bool}

def Fits (p : Links) (u : Markers.Word) :=
  ∀ b, Strand.gaps b p = gaps top bottom b u

variable {top bottom} {z : Link}

private theorem Fits.cons (h : Fits top bottom (z::p) u) :
    ∃ a v, u = a::v ∧ Fits top bottom [z] [a] ∧ Fits top bottom p v := by
  cases u with
  | nil => cases h false
  | cons a v =>
    refine ⟨a,v,rfl,fun b => ?_,fun b => ?_⟩
    · exact congrArg (fun t => [t]) (List.cons.inj (h b)).1
    · exact (List.cons.inj (h b)).2

private theorem Fits.join (h : Fits top bottom [z] [a]) (k : Fits top bottom p v) :
    Fits top bottom (z::p) (a::v) := by
  intro b
  exact (congrArg (fun c => c :: Strand.gaps b p) (List.cons.inj (h b)).1).trans
    (congrArg (List.cons _) (k b))

theorem Mix.batch {E : Markers.Graph} {pref : Markers.Word}
    (h : Mix p q bs d) (dart : E x.name x.sign y.name y.sign) (diff : x.name ≠ y.name)
    (src : Fits top bottom (p ++ r) (orient x.sign (A x.name)))
    (dst : orient y.sign (A y.name) = pref ++ v)
    (rest : Fits top bottom q v) :
    ∃ B w, Markers.Plan E p.length A B ∧ Fits top bottom r (orient x.sign (B x.name)) ∧
      orient y.sign (B y.name) = pref ++ w ∧ Fits top bottom d w ∧
      ∀ i, i ≠ x.name → i ≠ y.name → A i = B i := by
  induction h generalizing A pref v with
  | nil => exact ⟨A,v,.idle,src,dst,rest,fun _ _ _ => rfl⟩
  | @top p q d bs z h ih =>
    obtain ⟨a,w,e,f,g⟩ := Fits.cons src
    obtain ⟨C,k,hx,hy,same⟩ := pop dart diff e dst
    rw [←hx] at g
    rw [show pref ++ a::v = (pref ++ [a]) ++ v by simp] at hy
    obtain ⟨B,l,m,i,j,t,u⟩ := ih g hy rest
    refine ⟨B,a::l,.step k m,i,by simpa using j,f.join t,?_⟩
    intro n a b
    exact (same n a b).trans (u n a b)
  | @bottom p q d bs z h ih =>
    obtain ⟨a,w,rfl,f,g⟩ := rest.cons
    rw [show pref ++ a::w = (pref ++ [a]) ++ w by simp] at dst
    obtain ⟨B,l,m,i,j,t,u⟩ := ih src dst g
    exact ⟨B,a::l,m,i,by simpa using j,f.join t,u⟩

end Qwe.Rauzy.Shuffle
