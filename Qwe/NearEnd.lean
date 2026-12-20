import Qwe.NearDrop

/-! The two head occurrences are positive and also occur last
in the opposite rows. If the common start lies on a marker, the two
penultimate cells are the very same positive variable. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains Merge Diagram
variable {s t : State} {F : Frame} {m : Place} {u v : Row} {x y z : Cell}
    {i a b : Nat} {g h : Signed.Row}

theorem Cleared.root (c : Cleared s) (d : Displays F m s) (r : Regular F) :
    T F F.root ≠ B F F.root := by
  obtain ⟨x,y,u,v,g,h,e⟩ := c.aligned
  subst s
  have bad := forced_last (u := y::v) d r c.ok.1 c.ok.2.2
  intro eq
  have no : x.sign = !x.sign := (bad eq).2
  cases e : x.sign <;> simp [e] at no

def terminal (x y z : Cell) (u v : Row) (h g k : Signed.Row) : State :=
  (y :: (u ++ [x,⟨z.name,z.sign,g⟩]),
   (z::v) ++ edge x y false h k ++ [])

theorem terminal_info {k : Signed.Row} (c : Cleared (terminal x y z u v h g k)) :
    let s := terminal x y z u v h g k
    Other s x.name ∧ ¬Select.Neg s x.name := by
  let s := terminal x y z u v h g k
  have nd := c.ok.1.1
  have up := signAt_mem (x := x) nd (by simp [terminal])
  have dn := signAt_mem (x := ⟨x.name,x.sign,h⟩) (c.ok.1.2.nodup nd)
    (by simp [terminal,edge,Shuffle.chain])
  refine ⟨⟨by simp [Mem,terminal,names],?_,?_⟩,?_⟩
  · change x.name ≠ y.name
    simp [terminal,names,List.nodup_append] at nd; grind
  · change x.name ≠ z.name
    simp [terminal,names,List.nodup_append] at nd; grind
  · change ¬(signAt _ _ != signAt _ _) = true
    rw [up,dn]; simp


theorem terminal_read {P : Point} (c : Cleared s) (d : Displays F m s) (r : Regular F)
    (e : (P,initial m F.root s.1,g) ∈ F.top)
    (f : (P,initial m F.root s.1,h) ∈ F.bottom) :
    ∃ x y z u v l k, s = terminal x y z u v h l k ∧
      exit m x = P ∧ entry m y = initial m F.root s.1 ∧ x.gap = g := by
  obtain ⟨y,z,l,q,G,K,eq⟩ := c.aligned
  subst s
  have size := c.size
  have len := c.ok.1.2.length_eq
  simp [names] at size len
  have ne : l ≠ [] := by intro he; rw [he] at size; contradiction
  have ne' : q ≠ [] := by intro he; rw [he] at len; simp only [List.length_nil] at len; omega
  obtain ⟨u,x,rfl⟩ : ∃ u x, l = u ++ [x] := ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  obtain ⟨v,w,rfl⟩ : ∃ v w, q = v ++ [w] := ⟨_,_,(List.dropLast_concat_getLast ne').symm⟩
  have meet : entry m y = entry m z := d.meet
  have a : (exit m x,entry m y,x.gap) ∈ F.top := by
    rw [meet]
    apply d.top.mem_iff.mp
    change _ ∈ gaps m F.root ((y::(u++[x])) ++ [⟨z.name,z.sign,G⟩])
    rw [List.cons_append,List.append_assoc,←List.cons_append,gaps_append]
    exact List.mem_append_right _ List.mem_cons_self
  have b : (exit m w,entry m y,w.gap) ∈ F.bottom := by
    apply d.bottom.mem_iff.mp
    change _ ∈ gaps m F.root ((z::(v++[w])) ++ [⟨y.name,y.sign,K⟩])
    rw [List.cons_append,List.append_assoc,←List.cons_append,gaps_append]
    exact List.mem_append_right _ List.mem_cons_self
  change (P,entry m y,g) ∈ _ at e
  change (P,entry m y,h) ∈ _ at f
  have left : exit m x = P := (Splice.partner_of_mem r.top (d.reverse (b := false) a)).symm.trans
    (Splice.partner_of_mem r.top (d.reverse (b := false) e))
  have right : exit m w = P := (Splice.partner_of_mem r.bottom (d.reverse (b := true) b)).symm.trans
    (Splice.partner_of_mem r.bottom (d.reverse (b := true) f))
  have diff : exit m x ≠ entry m y := (d.gap_perfect r false).paired
    (List.mem_map_of_mem (f := fun z : Arc => (z.1,z.2.1)) a) |>.1
  have mx := (show x.name ∈ names (y :: ((u++[x]) ++ [⟨z.name,z.sign,G⟩])) by simp [names])
  have mw := c.ok.1.2.mem_iff.mpr (show w.name ∈ names (z :: ((v++[w]) ++ [⟨y.name,y.sign,K⟩]))
    by simp [names])
  obtain ⟨wn,ws⟩ := pin_inj d r mx mw diff (left.trans right.symm)
  have sg : x.sign = w.sign := by simpa using congrArg Bool.not ws
  rw [left] at a
  rw [right] at b
  have xu := (get_label r.top a).symm.trans (get_label r.top e)
  have wu := (get_label r.bottom b).symm.trans (get_label r.bottom f)
  exact ⟨x,y,z,u,v,G,K,by simp [terminal,edge,Shuffle.chain,wn,sg,←wu],left,rfl,xu⟩

end Qwe.Rauzy.Near
