import Qwe.PaperPointStep
import Qwe.PaperReconstructUnique
import Qwe.PaperExchangeResults

/-! The fixed points, not only the signs of a normalized row,
determine the endpoint of a numbered path. These statements apply
also to intermediate vertices that do not project onto P. -/
namespace Qwe.Rauzy.Diagram.Numbered
open Trace Qwe.PaperExchange Qwe.PaperExchange.Fields
variable {F : Frame} {m n : Place} {s t : State} {e : Point → Nat}
  {w v : Nat} {c : Board}

private theorem at_pack (xs : List Point) (f : Point → Nat)
    (small : ∀ x ∈ xs, f x < 16) (x : Point) (h : x ∈ xs) :
    atPt (PaperExchange.pack (xs.map f)) (xs.idxOf x) = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,PaperExchange.pack,Nat.add_comm (f y)]
    by_cases eq : x = y
    · subst y; rw [List.idxOf_cons_self,at_zero,low _ (small x h)]
    have ne : (y == x) = false := by simp [Ne.symm eq]
    have i : (y::ys).idxOf x = ys.idxOf x + 1 := by simp [List.idxOf_cons,ne]
    rw [i,atPt,Nat.mul_add,Nat.mul_one,Nat.add_comm _ 4,Nat.shiftRight_add]
    rw [show (16 * PaperExchange.pack (ys.map f) + f y) >>> 4 = PaperExchange.pack (ys.map f)
      from high _ (small y List.mem_cons_self)]
    exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) ((List.mem_cons.mp h).resolve_left eq)

/-- Number any small displayed diagram, with no preassigned cycle type. -/
theorem number (d : Trace.Good F m s) (sz : F.points.length ≤ 16) :
    ∃ e c w, Labeling F e ∧ Fits F e c ∧ Coordinates F e m s true w ∧
      c.n = s.1.length := by
  obtain ⟨l,r,q⟩ := List.mem_iff_append.mp (root_mem d)
  let xs := F.root :: (l ++ r)
  have eq : F.points.Perm xs := q ▸ List.perm_middle
  let num (x : Point) := xs.idxOf x
  have lab : Labeling F num := by
    have mem (x) (h : x ∈ F.points) : xs.idxOf x < xs.length :=
      List.idxOf_lt_length_of_mem (eq.mem_iff.mp h)
    refine ⟨List.idxOf_cons_self,fun x h => Nat.lt_of_lt_of_le (mem x h)
      (eq.length_eq ▸ sz),?_⟩
    intro x hx y hy same
    exact (List.getElem_idxOf (mem x hx)).symm.trans
      ((getElem_congr (rfl : xs = xs) same (mem x hx)).trans (List.getElem_idxOf (mem y hy)))
  let code (f : Point → Point) := PaperExchange.pack (xs.map (num ∘ f))
  let C : Board := ⟨s.1.length,code (G F false),code (G F true)⟩
  let L := code (A F m s true)
  let a := num (tip F m s false)
  have ha : a < 16 := lab.fits _ (d.tip_mem _)
  refine ⟨num,C,16 * L + a,lab,?_,⟨low L ha,?_⟩,rfl⟩
  · intro b x hx
    have spec := at_pack xs (num ∘ G F b)
      (fun z hz => lab.fits _ (d.gap_closed b (eq.mem_iff.mpr hz)).1) x (eq.mem_iff.mp hx)
    cases b <;> exact spec
  intro x hx
  rw [high L ha]
  exact at_pack xs (num ∘ A F m s true)
    (fun z hz => lab.fits _ (d.aux_closed true (eq.mem_iff.mpr hz)).1) x (eq.mem_iff.mp hx)

/-- The three packed inputs of a state have the meaning in §6.1 even
when the rows have not yet been constructed. -/
theorem from_cycles {a b h : Point} {M : List Pair} (reg : Regular F)
    (top : Reconstruct.symmetric F.top) (bottom : Reconstruct.symmetric F.bottom)
    (cover : ((Reconstruct.close F.root a h b M).map Prod.fst).Perm F.points)
    (up : Reconstruct.single F.points F.top (Reconstruct.close F.root a h b M) a)
    (down : Reconstruct.single F.points F.bottom (Reconstruct.close F.root b h a M) b)
    (head : lo w = e a)
    (packed : ∀ x ∈ F.points, atPt (hi w) (e x) =
      e (partner (Reconstruct.close F.root b h a M) x)) :
    ∃ s m, Trace.Good F m s ∧ Coordinates F e m s true w := by
  obtain ⟨s,m,val,dist,disp,_,ea,_,_,_,_,L,_⟩ := Reconstruct.recover reg top bottom cover up down
  refine ⟨s,m,⟨reg,disp,val,dist⟩,⟨head.trans (congrArg e ea.symm),?_⟩⟩
  intro x hx
  rw [packed x hx,←L]
  rfl

theorem identify (r : Labeling F e) (d : Trace.Good F m s) (u : Trace.Good F n t)
    (p : Coordinates F e m s true w) (q : Coordinates F e n t true w) :
    Equivalent s t := by
  apply Reconstruct.unique d u
  · intro x hx
    exact r.inj _ (d.aux_closed true hx).1 _ (u.aux_closed true hx).1
      ((p.mates x hx).symm.trans (q.mates x hx))
  exact r.inj _ (d.tip_mem false) _ (u.tip_mem false) (p.head.symm.trans q.head)

/-- An arbitrary numbered path joins the prescribed states modulo
the permitted signed renaming, with the directed gap labels intact. -/
theorem join (r : Labeling F e) (fit : Fits F e c) (d : Trace.Good F m s) (u : Trace.Good F n t)
    (p : Coordinates F e m s true w) (q : Coordinates F e n t true v)
    (path : PaperExchange.Path c w v) :
    ∃ as z, Rauzy.Path s as z ∧ Equivalent z t := by
  obtain ⟨_,_,_,a,g,k⟩ := reach r fit d p path
  exact ⟨_,_,a,identify r g u k q⟩

/-- Apply the actual component theorem for every five-name table
in Finite check 23(1), including the two-cycle types. -/
theorem exchange_five {g : Five} {i j : Nat} (table : g ∈ small)
    (vi : g.Valid i) (vj : g.Valid j) (r : Labeling F e) (fit : Fits F e g.c)
    (d : Trace.Good F m s) (u : Trace.Good F n t)
    (p : Coordinates F e m s true (g.state i)) (q : Coordinates F e n t true (g.state j))
    (eq : g.label i = g.label j) :
    (∃ as z, Rauzy.Path s as z ∧ Equivalent z t) ∧
    (∃ bs z, Rauzy.Path t bs z ∧ Equivalent z s) :=
  ⟨join r fit d u p q ((Five.component (verified table) vi vj).mpr eq),
   join r fit u d q p ((Five.component (verified table) vj vi).mpr eq.symm)⟩

end Qwe.Rauzy.Diagram.Numbered
