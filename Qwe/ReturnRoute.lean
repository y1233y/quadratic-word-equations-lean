import Qwe.ReturnSlots

/-! Convert the alternating comparisons of an induced path to the
two literal orders used for the signed-row round trip. The recursion
removes the first two vertices at a time and retains the parity of
the endpoint in the optional last vertex. -/
namespace Qwe.Rauzy.Return.Induced
open Select

variable {s t : State} {K : Nat → Prop} {q : Nat} {d r : Bool} {j k h : Nat} {p : Nat → Nat} {e : Act}
    {ps : Links} {o : Option Nat}

structure Tail (t : State) (K : Nat → Prop) (r : Bool) (p : Nat → Nat) (k h : Nat)
    (ps : Links) (o : Option Nat) : Prop where
  cover : ∀ z ∈ upper ps ++ o.toList, ∃ i, h < i ∧ i < k ∧ p i = z
  indices : ∀ z ∈ lower (p k) (p h) o ps, ∃ i, h ≤ i ∧ i ≤ k ∧ p i = z
  top : (upper ps ++ p k :: o.toList).Pairwise (fun i j => pos t r i < pos t r j)
  bot : (lower (p k) (p h) o ps).Pairwise (fun i j => pos t (!r) i < pos t (!r) j)
  big : h+1 < k → ps ≠ [] ∨ o ≠ none

theorem Tail.bound (a : Tail t K r p k h ps o) (small : h < k) :
    ∀ z ∈ upper ps ++ p k :: o.toList, ∃ i, h < i ∧ i ≤ k ∧ p i = z := by
  intro z hz
  rcases List.mem_append.mp hz with hm|hm
  · obtain ⟨i,l,b,eq⟩ := a.cover z (List.mem_append_left _ hm)
    exact ⟨_,l,Nat.le_of_lt b,eq⟩
  rcases List.mem_cons.mp hm with rfl|hm
  · exact ⟨k,small,Nat.le_refl _,rfl⟩
  obtain ⟨i,l,b,eq⟩ := a.cover z (List.mem_append_right _ hm)
  exact ⟨_,l,Nat.le_of_lt b,eq⟩

theorem Route.tail (f : Route t K r j k p) (ok : Orders t K j)
    (h : Nat) (lo : h < k) (even : h%2 = 0) :
    ∃ ps o, Tail t K r p k h ps o := by
  obtain ⟨_,down⟩ := (f.alternate ok lo).1 even
  by_cases one : k = h+1
  · subst k
    exact ⟨[],none,by simp [upper],
      by simp [lower]; exact ⟨⟨_,by omega,by omega,rfl⟩,⟨_,by omega,by omega,rfl⟩⟩,
      by simp [upper],by simp [lower,down],by omega⟩
  obtain ⟨up',dn'⟩ := (f.alternate ok (i := h+1) (by omega)).2 (by omega)
  by_cases two : k = h+2
  · subst k
    have last := (f.forward ok (i := h) (a := h+2) (by omega) (by omega)).2
    refine ⟨[],some (p (h+1)),?_,?_,?_,?_,fun _ => .inr (by simp)⟩
    · intro z hz
      simp only [upper,List.flatMap_nil,List.nil_append,Option.toList_some,List.mem_singleton] at hz
      exact ⟨h+1,by omega,by omega,hz.symm⟩
    · intro z hz
      simp only [lower,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨h+1,by omega,by omega,rfl⟩
      · exact ⟨h,by omega,by omega,rfl⟩
      · exact ⟨h+2,by omega,by omega,rfl⟩
    · simp [upper,up']
    · simp [lower,List.pairwise_cons,down,dn',last]
  obtain ⟨ps,o,z⟩ := f.tail ok (h+2) (by omega) (by omega)
  obtain ⟨up'',_⟩ := (f.alternate ok (i := h+2) (by omega)).1 (by omega)
  refine ⟨(p (h+1),p (h+2))::ps,o,?_,?_,?_,?_,fun _ => .inl (by simp)⟩
  · intro x hx
    change x ∈ p (h+2)::p (h+1)::(upper ps ++ o.toList) at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨h+2,by omega,by omega,rfl⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨h+1,by omega,by omega,rfl⟩
    obtain ⟨i,u,v,eq⟩ := z.cover x hx
    exact ⟨i,by omega,v,eq⟩
  · intro x hx
    rw [lower] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨h+1,by omega,by omega,rfl⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨h,by omega,by omega,rfl⟩
    obtain ⟨i,u,v,eq⟩ := z.indices x hx
    exact ⟨i,by omega,v,eq⟩
  · change (p (h+2)::p (h+1)::(upper ps ++ p k::o.toList)).Pairwise _
    rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,z.top⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact up'
      obtain ⟨i,u,v,rfl⟩ := z.bound (by omega) x hx
      by_cases e : i = h+3
      · subst i; exact up''
      exact (f.forward ok (by omega) v).1
    · intro x hx
      obtain ⟨i,u,v,rfl⟩ := z.bound (by omega) x hx
      exact (f.forward ok (by omega) v).1
  · rw [lower,List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,z.bot⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact down
      obtain ⟨i,u,v,rfl⟩ := z.indices x hx
      by_cases e : i = h+2
      · subst i; exact dn'
      exact (f.forward ok (by omega) v).2
    · intro x hx
      obtain ⟨i,u,v,rfl⟩ := z.indices x hx
      exact (f.forward ok (by omega) v).2
termination_by k-h

theorem Tail.substitute (z : Tail t K r p k h ps o) {s : State}
    (f : Route t K r j k p) (b : Bool) (a : Nat)
    (ha : a ≠ p k) :
    (lower (p k) a o ps).map (put s (p k) b) = lower (head s (!b)) a o ps := by
  have off : ∀ u ∈ upper ps ++ o.toList, u ≠ p k := by
    intro u hu
    obtain ⟨i,_,lt,rfl⟩ := z.cover u hu
    exact f.distinct lt (Nat.le_refl _)
  clear z
  induction ps generalizing a with
  | nil =>
    cases o with
    | none => simp [lower,put,ha]
    | some u =>
      have ne := off u (by simp [upper])
      simp [lower,put,ha,ne]
  | cons pair ps ih =>
    obtain ⟨u,v⟩ := pair
    have ne := off u (by simp [upper])
    have nv := off v (by simp [upper])
    have sub : ∀ x ∈ upper ps ++ o.toList, x ≠ p k :=
      fun x hx => off x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    rw [lower,lower,List.map_cons,List.map_cons,ih v nv sub]
    simp [put,ne,ha]

theorem frame (h : Distant s t K r j q) :
    ∃ a o ps, FrameOrder s r (head s r) a j (head s (!r)) o ps := by
  have a := h.toDiagram
  have u := a.orders
  have v := a.start
  obtain ⟨k,p,b,f,last⟩ := choose h
  obtain ⟨ps,o,z⟩ := f.tail u 0 (by omega) rfl
  have side : ∀ i ∈ p 0 :: (upper ps ++ o.toList), K i ∧ i ≠ q := by
    intro i hi
    rw [←last]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨f.live (Nat.zero_le _),f.distinct (by omega) (Nat.le_refl _)⟩
    obtain ⟨n,_,lo,rfl⟩ := z.cover i hi
    exact ⟨f.live (by omega),f.distinct lo (Nat.le_refl _)⟩
  have other : ∀ i ∈ upper ps ++ q :: o.toList,
      K i ∧ pos t r j < pos t r i := by
    rw [←last]
    intro i hi
    obtain ⟨n,lt,le,rfl⟩ := z.bound (by omega) i hi
    exact ⟨f.live le,f.high u lt le⟩
  have suffix : ∀ i ∈ lower q (p 0) o ps, K i := by
    rw [←last]
    intro i hi
    obtain ⟨n,_,le,rfl⟩ := z.indices i hi
    exact f.live le
  have first := side _ List.mem_cons_self
  refine ⟨p 0,o,ps,rfl,rfl,?_,?_,?_,a.head_neg _,a.head_neg _,a.j_neg,
    fun i hi => a.positive (side i hi).1 (side i hi).2,z.big (by omega)⟩
  · intro x hx
    simp only [top,List.mem_cons,List.mem_append] at hx
    have mem (y) (hy : y ∈ p 0 :: (upper ps ++ o.toList)) := a.stays (.inl (side y hy).1) (side y hy).2
    rcases hx with rfl|rfl|rfl|hm|rfl|hm
    · exact head_mem v _
    · exact mem _ List.mem_cons_self
    · exact a.stays (.inr rfl) a.j_ne
    · exact mem x (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    · exact head_mem v _
    · exact mem x (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
  · let L := p 0 :: j :: (upper ps ++ q :: o.toList)
    have good (i) (hi : i ∈ L) : K i ∨ i = j := by
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Or.inl first.1
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Or.inr rfl
      exact Or.inl (other i hi).1
    have up : L.Pairwise (fun i j => pos t r i < pos t r j) := by
      unfold L
      rw [List.pairwise_cons,List.pairwise_cons]
      refine ⟨?_,fun i hi => (other i hi).2,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact f.initial
        exact Nat.lt_trans f.initial (other i hi).2
      · rw [←last]; exact z.top
    have ok := a.ordered r good up
    have fix (l : List Nat) (incl : l ⊆ upper ps ++ o.toList) :
        l.map (put s q r) = l := by
      conv => rhs; rw [←List.map_id l]
      exact List.map_congr_left fun i hi =>
        ite_eq_right (side i (List.mem_cons_of_mem _ (incl hi))).2
    have left := fix (upper ps) (fun {_} hi => List.mem_append_left _ hi)
    have right := fix o.toList (fun {_} hi => List.mem_append_right _ hi)
    simp only [L,List.map_cons,List.map_append,left,right] at ok
    simpa [put,first.2,a.j_ne,top] using ok
  · let L := lower q (p 0) o ps ++ [j]
    have good (i) (hi : i ∈ L) : K i ∨ i = j := by
      rcases List.mem_append.mp hi with m|m
      · exact Or.inl (suffix _ m)
      obtain rfl := List.mem_singleton.mp m
      exact Or.inr rfl
    have dn : L.Pairwise (fun i j => pos t (!r) i < pos t (!r) j) := by
      unfold L
      rw [List.pairwise_append]
      refine ⟨?_,by simp,?_⟩
      · rw [←last]; exact z.bot
      · intro i hi y hy
        obtain rfl := List.mem_singleton.mp hy
        exact a.after (suffix i hi)
    have ok := a.ordered (!r) good dn
    have eq := z.substitute (s := s) f (!r) (p 0) (f.distinct (by omega) (Nat.le_refl _))
    rw [last,Bool.not_not] at eq
    simp only [L,List.map_append,eq,List.map_cons,List.map_nil] at ok
    simpa [put,a.j_ne,bot] using ok

end Qwe.Rauzy.Return.Induced
