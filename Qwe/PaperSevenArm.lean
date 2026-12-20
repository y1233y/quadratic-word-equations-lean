import Qwe.EightClear
import Qwe.EightRestore
import Qwe.Cleared
import Qwe.PaperOrderIso
import Qwe.PaperDiagramCount

/-! §8.2. Delete every pair outside a seven-name base except a
name lying in just one tail. In the resulting eight-name diagram
its endpoints may include one root neighbour. -/
namespace Qwe.Rauzy.Seven.Tail
open Diagram Select Promote Inversion
variable {s t : State} {i : Nat} {m : Place} {F : Frame}

/-- We can choose a member of the seven-name class in which P has
both tails empty. This makes the tails of the base in the original
state exactly the parts following the two opposing heads. -/
def Core (s : State) : Prop := ∃ t, Marked.Q t ∧ Clear t ∧ Emb t s id

private theorem inner (q : Marked.Q t) (c : Clear t) (a : Emb t s id) (i : Nat)
    (m : Mem t i) (o : Other s i) : Both s i := by
  have left : i ≠ X t := fun h => o.2.1 (h.trans a.x.symm)
  have right : i ≠ Y t := fun h => o.2.2 (h.trans a.y.symm)
  exact a.both q.1 ⟨⟨m,left,right⟩,
    Nat.lt_of_le_of_ne (c.1 _ m) (u_ne m (y_mem q.1) right),
    Nat.lt_of_le_of_ne (c.2 _ m) (v_ne q.1 m (x_mem q.1) left)⟩

private theorem admissible (q : Marked.Q t) (c : Clear t) (a : Emb t s id) :
    ∀ i ∈ names t.1, Inside s i := by
  intro i mi
  exact ⟨a.mem mi,fun out => out.2.1 (inner q c a i mi out.1).2.1⟩

/-- Recover the embedded seven names without requiring clear tails
in the ambient state. -/
private theorem recut (v : Proper s) (q : Marked.Q t) (c : Clear t) (a : Emb t s id) :
    ∃ r, Marked.Projects s r ∧ Marked.Q r ∧ (names r.1).Perm (names t.1) := by
  obtain ⟨r,pr,vr,perm,emb⟩ := pick v q.1.1.1
    (by rw [a.x]; exact x_mem q.1) (by rw [a.y]; exact y_mem q.1) (admissible q c a)
  have toR := a.factor emb (fun _ m => perm.mem_iff.mpr m)
  have same := toR.bare_of_length q.1 vr (by simpa [names] using perm.length_eq.symm)
  have one : Marked.cycles r = 1 := (bare_cycles q.1 vr same).symm.trans q.2.2.1
  have base := toR.base q.1 (base_of_Q q)
  have len : r.1.length = 7 := by simpa [names,q.2.1] using perm.length_eq
  exact ⟨r,pr,⟨vr,len,one,(visible_of_base vr base).projects vr.1 vr.2.1⟩,perm⟩

private theorem no_arm (c : Clear s) (v : Proper s) (a : Arm s i) : False := by
  have left : Left s i := Nat.lt_of_le_of_ne (c.1 i a.1.1)
    (u_ne a.1.1 (y_mem v) a.1.2.2)
  have right : Right s i := Nat.lt_of_le_of_ne (c.2 i a.1.1)
    (v_ne v a.1.1 (x_mem v) a.1.2.1)
  exact a.2.elim (fun h => h.2 right) (fun h => h.1 left)

/-- Restore one pair, retaining both heads. The eight-name projection
is proper, the restored pair occupies one tail and the other row
retains its root neighbour. -/
theorem project (v : Proper s) (b : Core s) (n : ¬ Clear s) :
    ∃ u r e, Marked.Projects s u ∧ Proper u ∧ u.1.length = 8 ∧ tails u ≠ 0 ∧
      Marked.Projects u r ∧ Marked.Q r ∧ (names u.1).Perm (e :: names r.1) ∧ Arm u e := by
  obtain ⟨t,q,c,a⟩ := b
  obtain ⟨e,arm⟩ := arm_of_not_clear v n
  have fresh : e ∉ names t.1 := by
    intro m
    obtain ⟨_,x,y⟩ := inner q c a e m arm.1
    exact arm.2.elim (fun h => h.2 y) (fun h => h.1 x)
  have nd := List.nodup_cons.mpr ⟨fresh,q.1.1.1⟩
  have inside : ∀ i ∈ e :: names t.1, Inside s i := by
    intro i mi
    rcases List.mem_cons.mp mi with rfl | h
    · exact inside_arm arm
    · exact admissible q c a _ h
  obtain ⟨u,p,vu,perm,emb⟩ := pick v nd
    (by rw [a.x]; exact List.mem_cons_of_mem _ (x_mem q.1))
    (by rw [a.y]; exact List.mem_cons_of_mem _ (y_mem q.1)) inside
  have there := emb.pull_arm vu (perm.mem_iff.mpr List.mem_cons_self) arm
  obtain ⟨r,pr,qr,w⟩ := recut vu q c
    (a.factor emb (fun _ mi => perm.mem_iff.mpr (List.mem_cons_of_mem _ mi)))
  exact ⟨_,_,e,p,vu,by simpa [names,q.2.1] using perm.length_eq,
    fun z => no_arm ((zero_iff_clear vu).mp z) vu there,
    pr,qr,perm.trans (w.symm.cons e),there⟩

private theorem last {u : Row} {j : Nat} (nd : (names u).Nodup) (mem : j ∈ names u)
    (lt : (names u).idxOf i < (names u).idxOf j) :
    ∃ l x, u = l ++ [x] ∧ x.name ∈ names u ∧ i ≠ x.name := by
  have nz : u ≠ [] := by rintro rfl; contradiction
  obtain ⟨l,x,eq⟩ : ∃ l x, u = l ++ [x] := ⟨_,_,(List.dropLast_concat_getLast nz).symm⟩
  refine ⟨_,_,eq,by simp [names,eq],?_⟩
  intro h
  have len := List.idxOf_lt_length_of_mem mem
  rw [eq] at nd
  rw [h,eq,Near.last_idx nd] at lt
  unfold names at lt
  rw [eq,names,List.length_map,List.length_append,List.length_singleton] at len
  omega

theorem safe (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t)
    (perm : (names s.1).Perm (i :: names t.1)) (arm : Arm s i) :
    (m i false ≠ T F F.root ∧ m i true ≠ T F F.root) ∨
    (m i false ≠ B F F.root ∧ m i true ≠ B F F.root) := by
  have hidden : Hidden s t i :=
    ⟨arm.1.1,(List.nodup_cons.mp (perm.nodup v.1.1)).1⟩
  rcases arm.2 with ⟨lt,_⟩ | ⟨_,lt⟩
  · obtain ⟨l,x,eq,mx,ne⟩ := last v.1.1 (y_mem v) lt
    have top : T F F.root = exit m x := exit_root (w := l) d r false eq
    have avoid (b : Bool) : m i b ≠ T F F.root := by
      rw [top,exit]
      exact fun h => ne (hidden.pin_inj v p q.1 d r mx h).1
    exact .inl ⟨avoid _,avoid _⟩
  · obtain ⟨l,x,eq,mx,ne⟩ := last (v.1.2.nodup v.1.1) (v.1.2.mem_iff.mp (x_mem v)) lt
    have bot : B F F.root = exit m x := exit_root (w := l) d r true eq
    have avoid (b : Bool) : m i b ≠ B F F.root := by
      rw [bot,exit]
      exact fun h => ne (hidden.pin_inj v p q.1 d r (v.1.2.mem_iff.mpr mx) h).1
    exact .inr ⟨avoid _,avoid _⟩

end Qwe.Rauzy.Seven.Tail
