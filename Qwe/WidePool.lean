import Qwe.Wide
import Qwe.NearRelabel
import Qwe.NearBasis

/-! Keeping the common start as a second free point suffices for
Proposition 11, by the stronger positive bound. Thus we need no
prescription of the common start during collection. -/
namespace Qwe.Rauzy.Near
open Marked Diagram Promote Select
variable {F : Frame} {s root : State} {z : Bool} {u : Row} {a b k : Nat}

def Displayed (F : Frame) (z : Bool) (u : Row) (s : State) :=
  Proper s ∧ blank s = normal z u ∧ ∃ m, Displays F m s

theorem free_pool (r : Regular F) (word : Bool → Row) :
    ∃ pool : List State, pool.length = 2 * F.points.length ^ 2 ∧
      ∀ z s, Displayed F z (word z) s → s ∈ pool := by
  let lists := fun p => Classical.choose (normal_both r word p)
  have size (l : List Point) : (l.flatMap lists).length = l.length * (2 * F.points.length) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul l.length,Nat.add_comm]
      exact congrArg (_ + ·) (Classical.choose_spec (normal_both r word p)).1
  refine ⟨F.points.flatMap lists,by rw [size,Nat.pow_two]; ac_rfl,?_⟩
  rintro z s ⟨v,h,m,d⟩
  have good : Trace.Good F m s := ⟨r,d,v.1,v.2.1⟩
  let p := initial m F.root s.1
  exact List.mem_flatMap.mpr ⟨p,good.origin_mem,
    (Classical.choose_spec (normal_both r word p)).2 _ _ ⟨v,h,m,d,fun _ => rfl⟩⟩

def wordSize (F : Frame) (z : Bool) := F.points.length / 2 - 4 - z.toNat

theorem word_size (h : blank s = normal z u) {m : Place} (d : Displays F m s) :
    u.length = wordSize F z := by
  have len : F.points.length = 2 * s.1.length := by
    rw [Frame.points,List.length_map,←d.top.length_eq,gaps_length]
  have l := congrArg (fun t : State => t.1.length) h
  unfold wordSize
  rw [len]
  cases z <;> simp [normal,blank] at l ⊢ <;> omega

/-- All assumptions here refer solely to the smaller pair. -/
def CollectReduced (W : Nat → Row) (k : Nat) :=
  ∀ {s : State} {i j : Nat}, Proper s → Clear s → Shape s i j → Clique s i j →
    ∃ t z n, Proper t ∧ blank t = normal z (W n) ∧
      (∀ x ∈ W n, x.sign = false) ∧ (W n).length = n ∧ Cost k s t ∧ Cost k t s

theorem quadratic_pool {W : Nat → Row} {le : a ≤ b}
    (budget : fiveCost + 12 + prepCost a ≤ b)
    (bases : ∀ {root}, Start root → 6 ≤ mu root → Nonempty (Basis root))
    (reduce : CollectReduced W k) :
    Wide.Pool (geometry a b le) (prepCost a + k + 269) := by
  intro root start hi
  obtain ⟨base⟩ := bases start hi
  let F := Cuts.core (frame root)
  let word := fun z => W (wordSize F z)
  obtain ⟨pool,size,hit⟩ := free_pool base.regular word
  obtain ⟨out,num,selectList⟩ := select_lists base.M base.L pool
  have bound : out.length ≤ 8 * root.1.length ^ 2 := by
    rw [num,size]
    have h := Nat.pow_le_pow_left (core_size start.1) 2
    rw [Nat.mul_pow] at h
    omega
  refine ⟨out,Nat.le_trans bound (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro s reg x y
  obtain ⟨v,i,j,rv,ctx,toV,fromV⟩ := prepare budget hi reg x y
  obtain ⟨u,i',j',A,vu,clear,sh,r,emb,showing,fit,out',back'⟩ := base.get rv ctx
  obtain ⟨t,z,n,vt,form,pos,size',p,q⟩ := reduce vu clear sh (clique_of_embedding ctx emb vu clear sh r)
  obtain ⟨m,d⟩ := (p.displays vu.1).mp showing
  have len : n = wordSize F z := size'.symm.trans (word_size form d)
  have mem := hit z t ⟨vt,by rw [form,len],m,d⟩
  obtain ⟨X,hx,f⟩ := expand_to base.M vu.1 p fit
  obtain ⟨Y,hy,g⟩ := expand_from base.M vt.1 q fit
  obtain ⟨Z,hz,found⟩ := selectList t mem X hx
  have first := ((toV.trans out').trans f).trans (adjust base.M vt form pos hx hz)
  have last := ((adjust base.M vt form pos hz hy).trans g).trans (back'.trans fromV)
  have cap := base.le
  have one := positive start.1
  have mul := Nat.le_mul_of_pos_right k one
  exact ⟨_,found,first.mono (by simp only [Nat.add_mul]; omega),
    last.mono (by simp only [Nat.add_mul]; omega)⟩

end Qwe.Rauzy.Near
