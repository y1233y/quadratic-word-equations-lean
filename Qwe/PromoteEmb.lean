import Qwe.PromoteMatrix
import Qwe.FilterProject
import Qwe.FiniteVisible

/-! Directed order embeddings preserving both heads. These include
renamings, projection followed by reinsertion, and path lifting. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

structure Emb (s t : State) (f : Nat → Nat) : Prop where
  inj : ∀ i j, f i = f j → i = j
  mem : ∀ {i}, Mem s i → Mem t (f i)
  x : X t = f (X s)
  y : Y t = f (Y s)
  neg : ∀ {i}, Mem s i → (Select.Neg t (f i) ↔ Select.Neg s i)
  u : ∀ {i j}, Mem s i → Mem s j → (U t (f i) < U t (f j) ↔ U s i < U s j)
  v : ∀ {i j}, Mem s i → Mem s j → (V t (f i) < V t (f j) ↔ V s i < V s j)

variable {s t r : State} {f g : Nat → Nat} {i j : Nat} {l : List Nat}

theorem Emb.trans (h : Emb s t f) (k : Emb t r g) : Emb s r (g ∘ f) :=
  ⟨fun i j e => h.inj i j (k.inj _ _ e),fun m => k.mem (h.mem m),
    k.x.trans (congrArg g h.x),k.y.trans (congrArg g h.y),
    fun m => (k.neg (h.mem m)).trans (h.neg m),
    fun m n => (k.u (h.mem m) (h.mem n)).trans (h.u m n),
    fun m n => (k.v (h.mem m) (h.mem n)).trans (h.v m n)⟩

theorem Emb.numbered (num : Numbering s t f) (v : Proper s) : Emb s t f :=
  ⟨num.inj,fun h => num.mem h,num.x v,num.y v,fun m => num.neg _ m,
    fun i j => by rw [num.u,num.u],fun i j => by rw [num.v,num.v]⟩

theorem Emb.other (h : Emb s t f) (o : Other s i) : Other t (f i) := by
  rw [Other,h.x,h.y]
  exact ⟨h.mem o.1,fun e => o.2.1 (h.inj _ _ e),fun e => o.2.2 (h.inj _ _ e)⟩

theorem Emb.both (h : Emb s t f) (v : Proper s) (b : Both s i) : Both t (f i) := by
  rw [Both,Left,Right,h.x,h.y,h.u b.1.1 (y_mem v),h.v b.1.1 (x_mem v)]
  exact ⟨h.other b.1,b.2⟩

theorem Emb.arm (h : Emb s t f) (v : Proper s) (a : Arm s i) : Arm t (f i) := by
  simp only [Arm,Left,Right,h.x,h.y,h.u a.1.1 (y_mem v),h.v a.1.1 (x_mem v)]
  exact ⟨h.other a.1,a.2⟩

theorem Emb.shape (h : Emb s t f) (v : Proper s) (p : Shape s i j) : Shape t (f i) (f j) := by
  have a := p.one.1.1
  have b := p.two.1.1
  refine ⟨?_,?_,h.both v p.one,h.both v p.two,(h.neg a).mpr p.minus,
    (h.neg b).mpr p.minus',(h.u a b).mpr p.up,(h.v a b).mpr p.down⟩
  · rw [h.x,h.neg (x_mem v)]; exact p.first
  · rw [h.y,h.neg (y_mem v)]; exact p.second

theorem Emb.base (h : Emb s t f) (v : Proper s) (a : Base s) : Base t := by
  obtain ⟨_,_,p⟩ := a
  exact ⟨_,_,h.shape v p⟩

theorem Emb.matrix (h : Emb s t f) (mi : Mem s i) (mj : Mem s j) :
    mat t (f i) (f j) = mat s i j := by
  by_cases eq : i = j
  · subst j
    exact Bool.eq_iff_iff.mpr ((diag ..).trans ((h.neg mi).trans (diag ..).symm))
  · have ne : f i ≠ f j := fun e => eq (h.inj _ _ e)
    simp only [mat,ite_eq_right ne,ite_eq_right eq,h.u mj mi,h.v mj mi]

theorem Emb.five (h : Emb s t f) (v : Proper s) (a : Five s) : Five t := by
  obtain ⟨i,j,e,p,o,ne,ne',full⟩ := a
  refine ⟨f i,f j,f e,h.shape v p,h.other o,fun eq => ne (h.inj _ _ eq),
    fun eq => ne' (h.inj _ _ eq),?_⟩
  have sub : ∀ z ∈ [X s,Y s,i,j,e], Mem s z := by
    simp [x_mem v,y_mem v,p.one.1.1,p.two.1.1,o.1]
  rw [h.x,h.y]
  exact full.map (f := f) (fun _ m _ n => h.matrix (sub _ m) (sub _ n))

theorem NumberedClear (v : Proper s) (num : Numbering s t f) (h : Clear s) : Clear t := by
  constructor
  · intro i hi
    rw [Mem,num.top] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [num.y v,num.u,num.u]
    exact h.1 _ hj
  · intro i hi
    rw [Mem,num.top] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [num.x v,num.v,num.v]
    exact h.2 _ hj

theorem NumberedFull (num : Numbering s t f) (v : Proper s)
    (h : Full (mat s) (names s.1)) : Full (mat t) (names t.1) := by
  rw [num.top]
  exact h.map (fun _ m _ n => (Emb.numbered num v).matrix m n)

theorem Emb.pull (h : Emb s t id) (v : Proper s) (p : Shape t i j) (mi : Mem s i) (mj : Mem s j) :
    Shape s i j := by
  have x : X t = X s := h.x
  have y : Y t = Y s := h.y
  have restrict {k : Nat} (mk : Mem s k) (o : Both t k) : Both s k := by
    rw [Both,Other,Left,Right,x,y] at o
    exact ⟨⟨mk,o.1.2⟩,(h.u mk (y_mem v)).mp o.2.1,(h.v mk (x_mem v)).mp o.2.2⟩
  refine ⟨?_,?_,restrict mi p.one,restrict mj p.two,(h.neg mi).mp p.minus,
    (h.neg mj).mp p.minus',(h.u mi mj).mp p.up,(h.v mi mj).mp p.down⟩
  · exact fun n => p.first (by rw [x]; exact (h.neg (x_mem v)).mpr n)
  · exact fun n => p.second (by rw [y]; exact (h.neg (y_mem v)).mpr n)

theorem Emb.pull_clear (h : Emb s t id) (v : Proper s) (c : Clear t) : Clear s :=
  ⟨fun _ m => Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (c.1 _ (h.mem m))
      (by rw [h.y]; exact (h.u (y_mem v) m).mpr lt),
    fun _ m => Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (c.2 _ (h.mem m))
      (by rw [h.x]; exact (h.v (x_mem v) m).mpr lt)⟩

end Qwe.Rauzy.Promote
