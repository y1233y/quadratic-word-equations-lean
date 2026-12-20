import Qwe.NearOrder

namespace Qwe.Rauzy.Near
open Select Promote Marked

variable {s : State} {i j x y z k : Nat}

structure Context (s : State) (i j : Nat) : Prop where
  ok : Proper s
  hi : 6 ≤ mu s
  far : Far s
  cl : Clear s
  sh : Shape s i j

def Slot (s : State) (i j k x : Nat) := Other s x ∧ band s i j x = k
def Middle (k : Nat) := k = 1 ∨ k = 3 ∨ k = 5

namespace Context

theorem rel_of_order (c : Context s i j) (o : Ordered s) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y) :
    RegularPair s k l x y := by
  have h := o i j c.sh x y m.1 n.1
  rwa [m.2,n.2] at h

theorem left (c : Context s i j) : Slot s i j 2 i := ⟨c.sh.one.1,by simp [band]⟩

theorem right (c : Context s i j) : Slot s i j 4 j := by
  have ne : j ≠ i := by have := c.sh.up; rintro rfl; omega
  exact ⟨c.sh.two.1,by simp [band,ne]⟩

theorem before_of_order (c : Context s i j) (o : Ordered s) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y)
    (lt : k < l) : U s x < U s y := by
  have neq : x ≠ y := by rintro rfl; have := m.2.symm.trans n.2; omega
  have := u_ne m.1.1 n.1.1 neq
  have h := (c.rel_of_order o n m).2.1
  omega

theorem below_of_order (c : Context s i j) (o : Ordered s) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y)
    (lt : lower k < lower l) : V s x < V s y := by
  have neq : x ≠ y := by rintro rfl; have := m.2.symm.trans n.2; subst l; omega
  have := v_ne c.ok m.1.1 n.1.1 neq
  have h := (c.rel_of_order o n m).2.2.1
  omega

theorem inner (c : Context s i j) (o : Other s x) :
    U s (X s) < U s x ∧ U s x < U s (Y s) ∧ V s (Y s) < V s x ∧ V s x < V s (X s) := by
  have := u_zero c.ok
  have := v_zero c.ok
  have := u_ne o.1 (x_mem c.ok) o.2.1
  have := v_ne c.ok o.1 (y_mem c.ok) o.2.2
  have := u_ne o.1 (y_mem c.ok) o.2.2
  have := v_ne c.ok o.1 (x_mem c.ok) o.2.1
  have := c.cl.1 x o.1
  have := c.cl.2 x o.1
  omega

theorem pos_of_order (c : Context s i j) (o : Ordered s) (m : Slot s i j k x) (h : Middle k) :
    Negative.negative (forget s) x = false :=
  Bool.eq_false_iff.mpr (fun p => by have := (c.rel_of_order o m m).1.mp p; unfold Middle at h; omega)

set_option maxHeartbeats 4000000 in
theorem triple_of_order (c : Context s i j) (o : Ordered s) (h : Middle k)
    (mx : Slot s i j k x) (my : Slot s i j k y) (mz : Slot s i j k z)
    (xy : U s x < U s y) (yz : U s y < U s z)
    (bad : (V s x < V s z ∧ V s z < V s y) ∨ (V s y < V s x ∧ V s x < V s z)) :
    False := by
  have px := c.pos_of_order o mx h
  have py := c.pos_of_order o my h
  have pz := c.pos_of_order o mz h
  have a := c.inner c.sh.one.1
  have b := c.inner c.sh.two.1
  have d := c.inner mx.1
  have e := c.inner my.1
  have f := c.inner mz.1
  have g := c.sh.up
  have h' := c.sh.down
  have negX := Bool.eq_false_iff.mpr c.sh.first
  have negY := Bool.eq_false_iff.mpr c.sh.second
  have ni := c.sh.minus
  have nj := c.sh.minus'
  unfold Select.Neg at ni nj
  have sub : ∀ a, a = X s ∨ a = Y s ∨ a = i ∨ a = j ∨ a = x ∨ a = y ∨ a = z →
      a ∈ names s.1 := by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    exact x_mem c.ok
    exact y_mem c.ok
    exact c.sh.one.1.1
    exact c.sh.two.1.1
    exact mx.1.1
    exact my.1.1
    exact mz.1.1
  have avoid (u w : List Nat) (perm : u.Perm w) (inc : u ⊆ names s.1)
      (up : u.Pairwise (fun i j => U s i < U s j)) (down : w.Pairwise (fun i j => V s i < V s j))
      (top : u.head? = some (X s)) (bot : w.head? = some (Y s)) : code s u w ∉ triples := by
    obtain ⟨_,pr,eq⟩ := ordered_project c.ok perm inc top bot up down
    exact triple_forbidden c.ok c.hi c.far pr eq
  rcases h with rfl|rfl|rfl
  · have beforexi := c.before_of_order o mx c.left (by decide)
    have beforexj := c.before_of_order o mx c.right (by decide)
    have beforeyi := c.before_of_order o my c.left (by decide)
    have beforeyj := c.before_of_order o my c.right (by decide)
    have beforezi := c.before_of_order o mz c.left (by decide)
    have beforezj := c.before_of_order o mz c.right (by decide)
    have belowxi := c.below_of_order o c.left mx (by decide)
    have belowxj := c.below_of_order o c.right mx (by decide)
    have belowyi := c.below_of_order o c.left my (by decide)
    have belowyj := c.below_of_order o c.right my (by decide)
    have belowzi := c.below_of_order o c.left mz (by decide)
    have belowzj := c.below_of_order o c.right mz (by decide)
    have ne10 : X s ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne20 : X s ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne21 : x ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne30 : X s ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne31 : x ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne32 : y ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne40 : X s ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne41 : x ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne42 : y ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne43 : z ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne50 : X s ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne51 : x ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne52 : y ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne53 : z ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne54 : i ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne60 : X s ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne61 : x ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne62 : y ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne63 : z ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne64 : i ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne65 : j ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    rcases bad with bad|bad
    · apply avoid [X s,x,y,z,i,j,Y s] [Y s,i,j,x,z,y,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide
    · apply avoid [X s,x,y,z,i,j,Y s] [Y s,i,j,y,x,z,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide
  · have beforexi := c.before_of_order o c.left mx (by decide)
    have beforexj := c.before_of_order o mx c.right (by decide)
    have beforeyi := c.before_of_order o c.left my (by decide)
    have beforeyj := c.before_of_order o my c.right (by decide)
    have beforezi := c.before_of_order o c.left mz (by decide)
    have beforezj := c.before_of_order o mz c.right (by decide)
    have belowxi := c.below_of_order o c.left mx (by decide)
    have belowxj := c.below_of_order o mx c.right (by decide)
    have belowyi := c.below_of_order o c.left my (by decide)
    have belowyj := c.below_of_order o my c.right (by decide)
    have belowzi := c.below_of_order o c.left mz (by decide)
    have belowzj := c.below_of_order o mz c.right (by decide)
    have ne10 : X s ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne20 : X s ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne21 : i ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne30 : X s ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne31 : i ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne32 : x ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne40 : X s ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne41 : i ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne42 : x ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne43 : y ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne50 : X s ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne51 : i ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne52 : x ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne53 : y ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne54 : z ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne60 : X s ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne61 : i ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne62 : x ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne63 : y ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne64 : z ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne65 : j ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    rcases bad with bad|bad
    · apply avoid [X s,i,x,y,z,j,Y s] [Y s,i,x,z,y,j,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide
    · apply avoid [X s,i,x,y,z,j,Y s] [Y s,i,y,x,z,j,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide
  · have beforexi := c.before_of_order o c.left mx (by decide)
    have beforexj := c.before_of_order o c.right mx (by decide)
    have beforeyi := c.before_of_order o c.left my (by decide)
    have beforeyj := c.before_of_order o c.right my (by decide)
    have beforezi := c.before_of_order o c.left mz (by decide)
    have beforezj := c.before_of_order o c.right mz (by decide)
    have belowxi := c.below_of_order o mx c.left (by decide)
    have belowxj := c.below_of_order o mx c.right (by decide)
    have belowyi := c.below_of_order o my c.left (by decide)
    have belowyj := c.below_of_order o my c.right (by decide)
    have belowzi := c.below_of_order o mz c.left (by decide)
    have belowzj := c.below_of_order o mz c.right (by decide)
    have ne10 : X s ≠ i := fun eq => by have := congrArg (U s) eq; omega
    have ne20 : X s ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne21 : i ≠ j := fun eq => by have := congrArg (U s) eq; omega
    have ne30 : X s ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne31 : i ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne32 : j ≠ x := fun eq => by have := congrArg (U s) eq; omega
    have ne40 : X s ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne41 : i ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne42 : j ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne43 : x ≠ y := fun eq => by have := congrArg (U s) eq; omega
    have ne50 : X s ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne51 : i ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne52 : j ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne53 : x ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne54 : y ≠ z := fun eq => by have := congrArg (U s) eq; omega
    have ne60 : X s ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne61 : i ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne62 : j ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne63 : x ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne64 : y ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    have ne65 : z ≠ Y s := fun eq => by have := congrArg (U s) eq; omega
    rcases bad with bad|bad
    · apply avoid [X s,i,j,x,y,z,Y s] [Y s,x,z,y,i,j,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide
    · apply avoid [X s,i,j,x,y,z,Y s] [Y s,y,x,z,i,j,X s]
      · rw [List.perm_iff_count]
        intro l
        simp only [List.count_cons,List.count_nil]
        omega
      · intro t ht; apply sub; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; grind
      · simp [List.pairwise_cons] <;> omega
      · simp [List.pairwise_cons] <;> omega
      · rfl
      · rfl
      · simp only [code,List.map_cons,List.map_nil,negX,negY,ni,nj,px,py,pz,List.idxOf_cons,beq_iff_eq,ne10,ne20,ne21,ne30,ne31,ne32,ne40,ne41,ne42,ne43,ne50,ne51,ne52,ne53,ne54,ne60,ne61,ne62,ne63,ne64,ne65, ↓reduceIte,Bool.false_eq_true]
        decide

theorem rel (c : Context s i j) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y) :
    RegularPair s k l x y :=
  c.rel_of_order (ordered c.ok c.hi c.far c.cl) m n

theorem before (c : Context s i j) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y)
    (lt : k < l) : U s x < U s y :=
  c.before_of_order (ordered c.ok c.hi c.far c.cl) m n lt

theorem below (c : Context s i j) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y)
    (lt : lower k < lower l) : V s x < V s y :=
  c.below_of_order (ordered c.ok c.hi c.far c.cl) m n lt

theorem pos (c : Context s i j) (m : Slot s i j k x) (h : Middle k) :
    Negative.negative (forget s) x = false :=
  c.pos_of_order (ordered c.ok c.hi c.far c.cl) m h

theorem triple (c : Context s i j) (h : Middle k)
    (mx : Slot s i j k x) (my : Slot s i j k y) (mz : Slot s i j k z)
    (xy : U s x < U s y) (yz : U s y < U s z)
    (bad : (V s x < V s z ∧ V s z < V s y) ∨ (V s y < V s x ∧ V s x < V s z)) :
    False :=
  c.triple_of_order (ordered c.ok c.hi c.far c.cl) h mx my mz xy yz bad

end Context
end Qwe.Rauzy.Near
