import Qwe.PaperPointLift

/-! Part (4) of finite check 23. Extract, from each certified edge,
the two seven-name presentations of the same numbered lift. The
identification of the rows fixes the directed gap labels. -/
namespace Qwe.Rauzy.Diagram.Numbered
open Qwe.PaperExchange Qwe.PaperExchange.Overlap

private theorem extract {α : Type} {f : α → Bool × List Nat} {xs : List α}
    {ok : Bool} {v : Nat}
    (pass : ((xs.map f).foldr combine (ok,[])).1 = true)
    (hit : v ∈ ((xs.map f).foldr combine (ok,[])).2) :
    ok = true ∧ ∃ x ∈ xs, (f x).1 = true ∧ v ∈ (f x).2 := by
  have base (ys : List α) (h : ((ys.map f).foldr combine (ok,[])).1 = true) :
      ok = true := by
    induction ys with
    | nil => exact h
    | cons a ys ih => exact ih (Bool.and_eq_true _ _ |>.mp h).2
  refine ⟨base _ pass,?_⟩
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.map_cons,List.foldr_cons,combine,Bool.and_eq_true,List.mem_append] at pass hit
    rcases hit with h|h
    · exact ⟨a,List.mem_cons_self,pass.1,h⟩
    obtain ⟨b,k,t⟩ := ih pass.2 h
    exact ⟨b,List.mem_cons_of_mem _ k,t⟩

def SameReading (w v : Nat) :=
  ∀ {F : Frame} {e : Point → Nat} {m n : Place} {s t : State},
    Labeling F e → Trace.Good F m s → Trace.Good F n t →
    Coordinates F e m s true w → Coordinates F e n t true v → Equivalent s t

def Shared (g : Overlap.Table) (u v : Nat) :=
  ∃ a ∈ anchors (u%2),
    let e := u/2
    let o := PaperExchange.pack (numbering g.c e)
    let t := canon a
    let moved := t.map (globalEdge o)
    let w := e :: moved
    ∃ f ∈ moved,
      let p := numbering g.c f
      let b := canon ((w.erase f).map (localEdge p))
      let x := Overlap.lift o e (extension g.top.c t)
      let y := Overlap.lift (PaperExchange.pack p) f (extension g.top.c b)
      g.eligible t = true ∧ g.top.col t = u%2+1 ∧ admissible g.c f = true ∧
      g.eligible b = true ∧ (g.top.col b = 1 ∨ g.top.col b = 2) ∧
      v = 2*f+(g.top.col b-1) ∧ extension g.c w ≠ 0 ∧
      x = extension g.c w ∧ y = extension g.c w ∧ SameReading x y

variable {g : Overlap.Table} {u v : Nat}

theorem shared (cert : g.Certified) (start : u ∈ g.nodeList) (edge : v ∈ (g.out u).2) :
    Shared g u v := by
  obtain ⟨_,a,mem,pass,hit⟩ := extract (Overlap.Table.correct cert start).1 edge
  obtain ⟨ok,f,hf,back,seen⟩ := extract pass hit
  refine ⟨a,mem,f,hf,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  unfold Overlap.Table.reverseLift at back seen
  split at back
  · rename_i fail
    rw [ite_eq_left fail] at seen
    contradiction
  · rename_i good
    rw [ite_eq_right good] at seen
    dsimp only at back seen
    split at back
    · rename_i fail
      rw [ite_eq_left fail] at seen
      contradiction
    · rename_i eligible
      rw [ite_eq_right eligible] at seen
      replace seen := List.mem_singleton.mp seen
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at back
      exact ⟨ok.1.1.1,ok.1.1.2,by simpa using good,
        by simpa using eligible,back.2,seen,ok.1.2,ok.2,back.1,
        fun r d h p q => identify r d h p (back.1.trans ok.2.symm ▸ q)⟩

inductive ReadChain (g : Overlap.Table) : Nat → Nat → Prop
  | refl {u : Nat} (a : u ∈ g.nodeList) : ReadChain g u u
  | step {u v : Nat} (a : u ∈ g.nodeList) (b : v ∈ g.nodeList)
      (e : Shared g u v ∨ Shared g v u) : ReadChain g u v
  | trans {x y z} : ReadChain g x y → ReadChain g y z → ReadChain g x z

theorem eight_readings (mem : g ∈ eight) (start : u ∈ g.nodeList)
    {e : Nat} (dest : e ∈ Overlap.options g.c) :
    ReadChain g u (2*e) ∨ ReadChain g u (2*e+1) := by
  have cert := (eight_checks mem).1
  have convert {v} (path : Overlap.Chain g u v) : ReadChain g u v := by
    clear start
    induction path with
    | refl a => exact .refl a
    | step a b p => exact .step a b (p.imp (shared cert a) (shared cert b))
    | trans _ _ h k => exact .trans h k
  exact (finiteCheck23.2.2.2 g mem u start e dest).imp convert convert

end Qwe.Rauzy.Diagram.Numbered
