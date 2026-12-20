import Qwe.NearEnd

/-! Rotating the upper penultimate variable onto the left creates
a contractible chain there. The bottom row does not change. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains Merge Diagram

variable {s t : State} {F : Frame} {m : Place} {u v : Row} {x y z : Cell}
    {h g k : Signed.Row}

def moved (x y z : Cell) (u v : Row) (h g k : Signed.Row) : State :=
  split x y [] (u ++ [⟨z.name,z.sign,g⟩]) (z::v) [] false h k

def joined (y z : Cell) (u v : Row) (g k : Signed.Row) : State :=
  fold y [] (u ++ [⟨z.name,z.sign,g⟩]) (z::v) [] false k

theorem exchange (x y z : Cell) (u v : Row) (h g k : Signed.Row) :
    Rotate (terminal x y z u v h g k) (moved x y z u v h g k) :=
  ⟨rfl,y::u,[x],⟨z.name,z.sign,g⟩,by simp [terminal],rfl⟩

theorem terminal_drop (c : Cleared (terminal x y z u v h g k))
    (p : Proper (joined y z u v g k)) :
    let t := joined y z u v g k
    Cleared t ∧ Emb t (terminal x y z u v h g k) id ∧ y.name ≠ Y t := by
  have a := c.ok.1
  have b := (exchange ..).valid a
  have r := split_drop b
  have info := terminal_info c
  let s := terminal x y z u v h g k
  let t := joined y z u v g k
  have drop : Drop s t x.name := by
    refine ⟨?_,r.bot,?_⟩
    · have nd : (names (y::u) ++ x.name :: [z.name]).Nodup := by
        simpa [names,terminal] using a.1
      have q := drop_row nd
      simpa [names,s,t,terminal,joined,fold] using q.symm
    · intro i mi
      refine Iff.trans ?_ (r.neg mi)
      change (signAt _ _ != signAt _ _) = true ↔ (signAt _ _ != signAt _ _) = true
      have m : i ∈ names (moved x y z u v h g k).1 := (r.mem.mp mi).1
      have eq := same_sign b.1 a.1 m (by
        intro w hw _
        simp [moved,split,terminal] at hw ⊢; grind)
      unfold moved at eq
      rw [eq]; exact Iff.rfl
  obtain ⟨ct,emb⟩ := c.drop drop p info.1 (fun neg => False.elim (info.2 neg))
  exact ⟨ct,emb,fun e => xy c.ok (e.trans emb.y.symm)⟩

theorem exchange_display (c : Cleared (terminal x y z u v h g k))
    (dis : Displays F m (terminal x y z u v h g k)) :
    ∃ n, Displays F n (moved x y z u v h g k) ∧
      exit n x = exit m x ∧ entry n y = entry m y := by
  let s := terminal x y z u v h g k
  let w := edge x y false h k
  let before : Row := x :: y :: (u ++ [⟨z.name,z.sign,g⟩])
  let after : Row := y :: (u ++ [x,⟨z.name,z.sign,g⟩])
  let bottom := z :: (v ++ w)
  have old : Displays F m (after,bottom) := by simpa [s,bottom,after,w,terminal] using dis
  have val : Valid (before,bottom) := by
    simpa [moved,split,before,bottom,w] using (exchange ..).valid c.ok.1
  have nz : x.name ≠ z.name := (terminal_info c).1.2.2
  have ny : y.name ≠ z.name := xy c.ok
  let n := shift m z (entry m x)
  have meet : initial n F.root bottom = initial n F.root before := by
    change entry n z = entry n x
    rw [show entry n z = _ from shifted_entry ..]
    simp [n,entry,shift,nz]
  have win : Win bottom before after :=
    Win.pos (x := z) (y := x) (u := y::u) (v := []) (g := g) nz.symm
  have step := win_advance win (show Valid (bottom,before) from ⟨val.2.nodup val.1,val.2.symm⟩) meet
  have back : advance n F.root bottom before = m := by
    change shift n z (entry n y) = m
    have e : entry n y = entry m z := by
      have j : entry m y = entry m z := old.meet
      simp [n,entry,shift,ny] at j ⊢
      exact j
    rw [e]
    funext i b
    by_cases yes : i = z.name ∧ b = z.sign
    · obtain ⟨rfl,rfl⟩ := yes
      simp [shift,entry]
    · simp [n,shift,yes]
  rw [back] at step
  have d : Displays F n (before,bottom) :=
    ⟨meet.symm,step.changed.symm.trans old.top,step.retained ▸ old.bottom⟩
  exact ⟨n,by simpa [moved,split,before,bottom,w] using d,
    by simp [n,exit,shift,nz],by simp [n,entry,shift,ny]⟩

end Qwe.Rauzy.Near
