import Qwe.OrderedProject

namespace Qwe.Rauzy.Near
open Select Finite Promote Inversion Marked
variable {s t root : State} {p : Local.Row} {a b k i j : Nat}

theorem flip (v : Proper s) : Proper s.swap := by
  refine ⟨⟨v.1.2.nodup v.1.1,v.1.2.symm⟩,?_,Diagram.irred_swap v.1 v.2.2⟩
  obtain ⟨x,y,l,r,h,g,d⟩ := v.2.1
  exact ⟨y,x,r,l,g,h,d.symm⟩

theorem swap_sign (s : State) (i : Nat) :
    Negative.negative (forget s.swap) i = Negative.negative (forget s) i := by
  simp only [Negative.negative,forget,strip,Prod.fst_swap,Prod.snd_swap,bne_comm]

theorem swap_mat (s : State) : mat s.swap = mat s := by
  funext i j
  simp only [mat,swap_sign,U,V,Prod.fst_swap,Prod.snd_swap,Bool.xor_comm]
  rfl

theorem swap_shape (v : Proper s) (sh : Shape s i j) : Shape s.swap i j := by
  have bo (z : Nat) (h : Both s z) : Both s.swap z :=
    ⟨⟨v.1.2.mem_iff.mp h.1.1,h.1.2.2,h.1.2.1⟩,h.2.2,h.2.1⟩
  exact ⟨by rw [Select.Neg,swap_sign]; exact sh.second,
    by rw [Select.Neg,swap_sign]; exact sh.first,bo i sh.one,bo j sh.two,
    by rw [Select.Neg,swap_sign]; exact sh.minus,by rw [Select.Neg,swap_sign]; exact sh.minus',
    sh.down,sh.up⟩

theorem swap_active (v : Proper s) (h : ActiveFive s) : ActiveFive s.swap := by
  obtain ⟨i,j,e,sh,o,m,ne,ne',full⟩ := h
  refine ⟨i,j,e,swap_shape v sh,⟨v.1.2.mem_iff.mp o.1,o.2.2,o.2.1⟩,
    ⟨v.1.2.mem_iff.mp o.1,fun z => m.2 ⟨o,z.2.2,z.2.1⟩⟩,ne,ne',?_⟩
  rw [swap_mat]
  exact full.perm (List.Perm.swap _ _ _)

theorem swap_selected (h : HasFive s) : HasFive s.swap := by
  obtain ⟨z,v,⟨n,⟨i,j,p⟩,one⟩,k,top,bot,f,d,inj,sur,eq⟩ := h
  have len : z.swap.1.length = 5 := by
    simpa [names,n] using v.1.2.length_eq.symm
  exact ⟨z.swap,flip v,⟨len,⟨_,_,swap_shape v p⟩,(Seven.swap_cycles v (flip v)).trans one⟩,
    k,bot,top,f,d,inj,sur,congrArg Prod.swap eq⟩

theorem swap_visible (v : Proper s) (h : VisibleP s) : VisibleP s.swap := by
  obtain ⟨_,_,p⟩ := base_of_visible v h
  exact visible_of_base (flip v) ⟨_,_,swap_shape v p⟩

theorem definition31_swap (le : a ≤ b) (enough : radius ≤ a) (v : Proper s)
    (hi : 6 ≤ mu s) (pr : Projects s.swap t) (h : Bare (state p) t) (req : Local.Passes p) :
    (geometry a b le).X s ∨ (geometry a b le).Y s := by
  rcases cases31 req with lp|forward
  · obtain ⟨z,vz,f,g,r⟩ := to_visible (flip v) pr h lp
    have m : SmallSize.bound 7 ≤ a * s.1.length := by
      exact Nat.le_trans (by unfold radius at enough; omega) (Nat.le_mul_of_pos_right _ (positive v))
    have vp := flip vz
    exact .inl ⟨_,vp,(swap_visible vz f).four vp.1 vp.2.1,
      (Shuffle.swap_cost g).mono m,(Shuffle.swap_cost r).mono m⟩
  · obtain ⟨r,vr,act,go⟩ := through_five (flip v) pr h forward
    have cost : Cost 12 r.swap s := Shuffle.swap_cost go
    have high := Marked.high (Linked.edge (flip vr) v cost).symm hi
    obtain ⟨z,vz,sz,_,back⟩ := cycle_round (flip vr) high (swap_selected act)
    refine .inr ⟨_,vz,sz,(back.cost.trans cost).mono ?_⟩
    change _ ≤ a * s.1.length
    rw [length cost]
    have k : fiveCost + 12 ≤ a := by unfold radius at enough; omega
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ k)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (positive v)) _

theorem test_swap (le : a ≤ b) (enough : radius ≤ a) (v : Proper s)
    (hi : 6 ≤ mu s) (pr : Projects s.swap t) (h : Bare (state p) t) (req : p ∈ Local.required) :
    (geometry a b le).X s ∨ (geometry a b le).Y s :=
  definition31_swap le enough v hi pr h (Local.allPass p req)

theorem exclusion (le : a ≤ b) (enough : radius + k ≤ a)
    (ex : (geometry a b le).Exterior root s)
    (go : Cost (k*s.1.length) s t) (back : Cost (k*s.1.length) t s)
    (hit : (geometry radius radius (Nat.le_refl _)).X t ∨
      (geometry radius radius (Nat.le_refl _)).Y t) : False := by
  have cap : radius * t.1.length + k*s.1.length ≤ a * s.1.length := by
    rw [←length go,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ enough
  rcases hit with ⟨z,v,h,x,y⟩ | ⟨z,v,h,y⟩
  · exact ex.2.2.1 ⟨_,v,h,(go.trans x).mono (by rw [Nat.add_comm]; exact cap),
      (y.trans back).mono cap⟩
  · exact ex.2.2.2 ⟨_,v,h,(y.trans back).mono cap⟩

theorem ordered_after (le : a ≤ b) (enough : radius + k ≤ a)
    (hi : 6 ≤ mu root) (ex : (geometry a b le).Exterior root s)
    (vt : Proper t) (go : Cost (k*s.1.length) s t) (back : Cost (k*s.1.length) t s)
    {u w : List Nat} (perm : u.Perm w) (sub : u ⊆ names t.1)
    (head : u.head? = some (X t)) (head' : w.head? = some (Y t))
    (up : u.Pairwise (fun i j => U t i < U t j))
    (down : w.Pairwise (fun i j => V t i < V t j)) : code t u w ∉ Local.required := by
  obtain ⟨_,pr,h⟩ := ordered_project vt perm sub head head' up down
  have high := Marked.high (ex.1.2.2.trans (.edge ex.1.1 vt go)) hi
  exact fun req => exclusion le enough ex go back
    (local_test (Nat.le_refl _) (Nat.le_refl _) vt high pr h req)

theorem ordered_outside (le : a ≤ b) (enough : radius ≤ a)
    (hi : 6 ≤ mu root) (ex : (geometry a b le).Exterior root s)
    {u w : List Nat} (perm : u.Perm w) (sub : u ⊆ names s.1)
    (head : u.head? = some (X s)) (head' : w.head? = some (Y s))
    (up : u.Pairwise (fun i j => U s i < U s j))
    (down : w.Pairwise (fun i j => V s i < V s j)) : code s u w ∉ Local.required := by
  have c : Cost (0*s.1.length) s s := (Equivalent.refl _).cost.mono (Nat.zero_le _)
  exact ordered_after le (k := 0) enough hi ex ex.1.1 c c perm sub head head' up down

theorem ordered_after_swap (le : a ≤ b) (enough : radius + k ≤ a)
    (hi : 6 ≤ mu root) (ex : (geometry a b le).Exterior root s)
    (vt : Proper t) (go : Cost (k*s.1.length) s t) (back : Cost (k*s.1.length) t s)
    {u w : List Nat} (perm : u.Perm w) (sub : u ⊆ names t.2)
    (head : u.head? = some (Y t)) (head' : w.head? = some (X t))
    (up : u.Pairwise (fun i j => V t i < V t j))
    (down : w.Pairwise (fun i j => U t i < U t j)) : code t u w ∉ Local.required := by
  obtain ⟨_,pr,h⟩ := ordered_project (flip vt) perm sub head head' up down
  have same : code t.swap u w = code t u w := by simp only [code,swap_sign]
  rw [same] at h
  have high := Marked.high (ex.1.2.2.trans (.edge ex.1.1 vt go)) hi
  exact fun req => exclusion le enough ex go back
    (test_swap (Nat.le_refl _) (Nat.le_refl _) vt high pr h req)

theorem ordered_outside_swap (le : a ≤ b) (enough : radius ≤ a)
    (hi : 6 ≤ mu root) (ex : (geometry a b le).Exterior root s)
    {u w : List Nat} (perm : u.Perm w) (sub : u ⊆ names s.2)
    (head : u.head? = some (Y s)) (head' : w.head? = some (X s))
    (up : u.Pairwise (fun i j => V s i < V s j))
    (down : w.Pairwise (fun i j => U s i < U s j)) : code s u w ∉ Local.required := by
  have c : Cost (0*s.1.length) s s := (Equivalent.refl _).cost.mono (Nat.zero_le _)
  exact ordered_after_swap le (k := 0) enough hi ex ex.1.1 c c perm sub head head' up down

end Qwe.Rauzy.Near
