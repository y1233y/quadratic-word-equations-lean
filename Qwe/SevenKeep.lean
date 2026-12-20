import Qwe.SevenMeet

/-! §9. A signed renaming carries the seven selected variables and
every hidden pair with it. The orientation of a chosen pair can thus
be fixed without changing any of the other unordered pairs. -/
namespace Qwe.Rauzy
open Diagram Select
variable {s t u w : State} {m n : Place} {F : Frame} {i j : Nat} {e : Bool}

namespace Seven

def Hides (s t : State) (m : Place) (x y : Point) : Prop :=
  ∃ i b, Hidden s t i ∧ m i b = x ∧ m i (!b) = y

theorem rename_Q (v : Proper s) (p : Marked.Projects s t) (q : Marked.Q t)
    (f : Nat → Nat) (d : Nat → Bool) (hf : ∀ i j, f i = f j → i = j)
    (sf : ∀ j, ∃ i, f i = j) :
    ∃ w, Marked.Projects (rename f d s) w ∧ Marked.Q w ∧
      names w.1 = (names t.1).map f := by
  obtain ⟨k,_,top,bot,model⟩ := p
  let g j := Classical.choose (sf j)
  have left (i : Nat) : g (f i) = i := hf _ _ (Classical.choose_spec (sf _))
  let r := k ∘ g
  have ready {l : Row} (h : Plus.Ready k l) : Plus.Ready r (l.map (paint f d)) := by
    obtain ⟨c,l,rfl,h⟩ := h
    exact ⟨_,_,rfl,by simp [r,paint,left,h]⟩
  have a : Equivalent s (rename f d s) := ⟨f,d,hf,sf,rfl⟩
  have vs := a.proper v
  obtain ⟨w,D,new⟩ := Projection.project r vs.1 vs.2.1 (ready top) (ready bot)
  refine ⟨w,⟨r,D,ready top,ready bot,new⟩,q.of_bare ?_,?_⟩
  · have row (l : Row) : (l.filter (fun x => k x.name)).map (paint f d) =
        (l.map (paint f d)).filter (fun x => r x.name) := by
      rw [List.filter_map]
      exact congrArg (List.map _) (List.filter_congr fun x _ => congrArg k (left x.name).symm)
    rw [Bare,←model.blank_restrict,←new.blank_restrict]
    exact Equivalent.bare ⟨f,d,hf,sf,Prod.ext (row _) (row _)⟩
  · rw [new.left,model.left,rename]
    simp only [names_paint,List.filter_map,show r ∘ f = k from funext fun i => congrArg k (left i)]

private theorem keep (v : Proper s) (p : Marked.Projects s t) (q : Marked.Q t)
    (a : Displays F m s) (f : Nat → Nat) (d : Nat → Bool)
    (hf : ∀ i j, f i = f j → i = j) (sf : ∀ j, ∃ i, f i = j) :
    ∃ w n, Marked.Projects (rename f d s) w ∧ Marked.Q w ∧ Displays F n (rename f d s) ∧
      (∀ i b, n (f i) b = m i (b != d i)) ∧
      (∀ i, Hidden s t i ↔ Hidden (rename f d s) w (f i)) ∧
      ∀ x y, Hides s t m x y ↔ Hides (rename f d s) w n x y := by
  obtain ⟨w,proj,Q,eq⟩ := rename_Q v p q f d hf sf
  obtain ⟨n,disp,pin⟩ := Align.display a f d hf sf
  have hidden (i : Nat) : Hidden s t i ↔ Hidden (rename f d s) w (f i) := by
    have mem (l : List Nat) : f i ∈ l.map f ↔ i ∈ l := by
      refine ⟨fun h => ?_,List.mem_map_of_mem⟩
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      exact hf j i e ▸ hj
    simp only [Hidden,eq,rename,names_paint,mem]
  refine ⟨w,n,proj,Q,disp,pin,hidden,fun x y => ?_⟩
  constructor
  · rintro ⟨i,b,h,rfl,rfl⟩
    refine ⟨f i,b != d i,(hidden i).mp h,?_,?_⟩
    · simp [pin]
    · rw [pin]
      cases b <;> cases d i <;> rfl
  · rintro ⟨j,b,h,rfl,rfl⟩
    obtain ⟨i,rfl⟩ := sf j
    refine ⟨i,b != d i,(hidden i).mpr h,(pin i b).symm,?_⟩
    rw [pin]
    cases b <;> cases d i <;> rfl

end Seven
open Seven

theorem Equivalent.keep_Q (e : Equivalent s u) (v : Proper s) (p : Marked.Projects s t)
    (q : Marked.Q t) (a : Displays F m s) :
    ∃ w n, Marked.Projects u w ∧ Marked.Q w ∧ Displays F n u ∧
      ∀ x y, Hides s t m x y ↔ Hides u w n x y := by
  obtain ⟨f,d,hf,sf,rfl⟩ := e
  obtain ⟨w,n,p,q,a,_,_,h⟩ := Seven.keep v p q a f d hf sf
  exact ⟨w,n,p,q,a,h⟩

namespace Seven

theorem align_Q (vs : Proper s) (vt : Proper t) (len : s.1.length = t.1.length)
    (hi : Other s i) (hj : Other t j) (_ds : Displays F m s) (dt : Displays F n t)
    (a : n j e = m i false) (b : n j (!e) = m i true)
    (p : Marked.Projects t w) (q : Marked.Q w) (h : Hidden t w j) :
    ∃ v o z, Equivalent t v ∧ (names s.1).Perm (names v.1) ∧ Displays F o v ∧ o i = m i ∧
      Marked.Projects v z ∧ Marked.Q z ∧ Hidden v z i ∧
      ∀ x y, Hides t w n x y ↔ Hides v z o x y := by
  obtain ⟨f,hf,sf,eq,perm⟩ := Align.match_names vs vt len hi.1 hj.1
  let d := fun x => if x = j then e else false
  obtain ⟨z,o,pz,qz,disp,pin,hidden,pairs⟩ := keep vt p q dt f d hf sf
  refine ⟨_,o,z,⟨f,d,hf,sf,rfl⟩,?_,disp,?_,pz,qz,?_,pairs⟩
  · simpa only [rename,names_paint] using perm
  · funext k
    have hit : o i k = n j (k != e) := by simpa [eq,d] using pin j k
    rw [hit]
    cases k
    · simpa using a
    · simpa using b
  · rw [←eq]
    exact (hidden j).mp h

end Seven
end Qwe.Rauzy
