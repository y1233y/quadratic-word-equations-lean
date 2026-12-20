import Qwe.RauzyCore
import Qwe.AssemblyLoops

/-!
# Finite shortening for a bounded number of names (§6)

The two rows keep their own alphabets of names and gaps. An ordinary
move can reverse a gap, but it cannot create a new gap or move one
between rows. We enumerate rows of the original length over this finite
alphabet, allowing repetitions in the enumeration. Deletion of loops
uses literal equality including gap contents, signs and names.

The resulting constant depends on the absolute bound on the number
of names. This does not impose that bound on all states of small μ.
-/
namespace Qwe.Rauzy
namespace SmallSize

private def product {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (x,·))

private theorem product_len {α β : Type} (xs : List α) (ys : List β) :
    (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    change (ys.map (x,·) ++ product xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem product_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ product xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private def strings {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (product xs (strings xs n)).map (fun p => p.1 :: p.2)

private theorem strings_len {α : Type} (xs : List α) (n : Nat) :
    (strings xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,List.length_map,product_len,ih,Nat.pow_succ,Nat.mul_comm]

private theorem strings_mem {α : Type} {xs w : List α} (sub : w ⊆ xs) :
    w ∈ strings xs w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons x w ih =>
    have t := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    exact List.mem_map.mpr ⟨(x,w),product_mem (sub List.mem_cons_self) t,rfl⟩

def gaps (u : Row) := u.flatMap fun c => [c.gap,Signed.bar c.gap]

def cells (u : Row) : List Cell :=
  (product (names u) (product [false,true] (gaps u))).map
    (fun p => ⟨p.1,p.2.1,p.2.2⟩)

def rows (u : Row) := strings (cells u) u.length

def pool (s : State) : List State := product (rows s.1) (rows s.2)

def rowBound (n : Nat) := (n * (2 * (2 * n))) ^ n

def bound (n : Nat) := rowBound n * rowBound n + 1

theorem gaps_len (u : Row) : (gaps u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    change ([c.gap,Signed.bar c.gap] ++ gaps u).length = _
    simp [ih,Nat.mul_succ,Nat.add_comm]; omega

theorem rows_len (u : Row) : (rows u).length = rowBound u.length := by
  rw [rows,strings_len,cells,List.length_map,product_len,product_len,gaps_len,names,List.length_map]
  rfl

theorem pool_len (s : State) (v : Valid s) : (pool s).length + 1 = bound s.1.length := by
  have le : s.1.length = s.2.length := by simpa [names] using v.2.length_eq
  rw [pool,product_len,rows_len,rows_len,← le,bound]

theorem bound_mono {n b : Nat} (le : n ≤ b) : bound n ≤ bound b := by
  by_cases zero : b = 0
  · have h : n = b := by omega
    simp [h]
  have pos : 0 < b * (2 * (2 * b)) := Nat.mul_pos (by omega) (by omega)
  have lift := Nat.mul_le_mul le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 le))
  have h : rowBound n ≤ rowBound b :=
    Nat.le_trans (Nat.pow_le_pow_left lift n) (Nat.pow_le_pow_right pos le)
  exact Nat.add_le_add_right (Nat.mul_le_mul h h) _

private theorem gap_perm {u v w : Row} (m : Win u v w) : (gaps v).Perm (gaps w) := by
  cases m with
  | pos =>
    exact List.perm_middle.symm.flatMap_right (fun c : Cell => [c.gap,Signed.bar c.gap])
  | @neg x y g a u v diff =>
    simp only [gaps,List.flatMap_append,List.flatMap_cons,Signed.bar_bar]
    exact (List.perm_append_comm_assoc ..).trans (.append_left _ (List.Perm.swap ..))

private def Inside (s t : State) :=
  (names s.1).Perm (names t.1) ∧ (names s.2).Perm (names t.2) ∧
  (gaps s.1).Perm (gaps t.1) ∧ (gaps s.2).Perm (gaps t.2)

private theorem advance {root s t : State} {a : Act} (ins : Inside root s) (m : Move s a t) :
    Inside root t := by
  rcases a with ⟨b,d⟩
  obtain ⟨l,r,u,v⟩ := ins
  obtain ⟨l',r'⟩ := m.1.order
  refine ⟨l.trans l',r.trans r',u.trans ?_,v.trans ?_⟩
  · have turn : Turn s b t := m.1
    cases turn with
    | top => exact .rfl
    | bottom w _ => exact gap_perm w
  · have turn : Turn s b t := m.1
    cases turn with
    | top w _ => exact gap_perm w
    | bottom => exact .rfl

private theorem rows_mem {u v : Row} (ns : (names u).Perm (names v))
    (gs : (gaps u).Perm (gaps v)) : v ∈ rows u := by
  have eq : u.length = v.length := by simpa [names] using ns.length_eq
  rw [rows,eq]
  apply strings_mem
  intro c mc
  have n : c.name ∈ names u := ns.mem_iff.mpr (List.mem_map_of_mem mc)
  have g : c.gap ∈ gaps u := gs.mem_iff.mpr
    (List.mem_flatMap.mpr ⟨c,mc,List.mem_cons_self⟩)
  have sign : c.sign ∈ [false,true] := by cases c.sign <;> simp
  exact List.mem_map.mpr ⟨(c.name,c.sign,c.gap),product_mem n (product_mem sign g),rfl⟩

private theorem inside_mem {s t : State} (h : Inside s t) : t ∈ pool s :=
  product_mem (rows_mem h.1 h.2.2.1) (rows_mem h.2.1 h.2.2.2)

private def Short (n : Nat) (s t : State) :=
  ∃ as, Path s as t ∧ as.length ≤ n

private theorem add {s t u : State} {i j : Nat} (p : Short i s t) (q : Short j t u) :
    Short (i+j) s u := by
  obtain ⟨as,l,la⟩ := p
  obtain ⟨bs,r,lb⟩ := q
  exact ⟨as ++ bs,l.append r,by rw [List.length_append]; exact Nat.add_le_add la lb⟩

private theorem mono {s t : State} {i j : Nat} (le : i ≤ j) (h : Short i s t) :
    Short j s t := by
  obtain ⟨as,p,c⟩ := h
  exact ⟨as,p,Nat.le_trans c le⟩

private theorem visit {s t root : State} {as : List Act} (p : Path s as t)
    (h : Inside root s) :
    ∃ l, l ⊆ pool root ∧ Assembly.Hops (Short 1) s l t := by
  induction p with
  | nil => exact ⟨[],List.nil_subset _,.done ⟨[],.nil _,by decide⟩⟩
  | @cons s v t a as m _ ih =>
    have next := advance h m
    obtain ⟨l,sub,tail⟩ := ih next
    refine ⟨v::l,?_,.via ⟨[a],.cons m (.nil _),by simp⟩ tail⟩
    intro z mz
    rcases List.mem_cons.mp mz with rfl | mem
    · exact inside_mem next
    · exact sub mem

/-- A stronger version with literal endpoints and a bound on steps.
    This uses no irreducibility hypothesis and no condition on gap labels. -/
theorem shorten {s t : State} {as : List Act} (valid : Valid s) (p : Path s as t) :
    ∃ bs, Path s bs t ∧ bs.length ≤ bound s.1.length := by
  obtain ⟨l,sub,h⟩ := visit (root := s) p ⟨.rfl,.rfl,.rfl,.rfl⟩
  have shorter := h.bounded sub (fun a b => add a b) (fun le a => mono le a)
  rw [Nat.mul_one,pool_len _ valid] at shorter
  exact shorter

theorem cost {s t : State} {as : List Act} {B : Nat}
    (valid : Valid s) (p : Path s as t) (le : s.1.length ≤ B) :
    Cost (bound B) s t := by
  obtain ⟨bs,q,c⟩ := shorten valid p
  exact (Cost.of_path q).mono (Nat.le_trans (runs_le_length _) (Nat.le_trans c (bound_mono le)))

end SmallSize

/-- The bounded-size instance of the small-rank argument. -/
theorem small_size (B : Nat) :
    ∃ K, ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t →
      Path s as t → s.1.length ≤ B → Cost (K * s.1.length^2) s t := by
  refine ⟨SmallSize.bound B,?_⟩
  intro s t as valid dist _ p le
  have pos : 0 < s.1.length := by
    obtain ⟨x,_,u,_,eq,_,_⟩ := dist
    have h := congrArg List.length eq
    simp [forget,strip,names] at h
    omega
  exact (SmallSize.cost valid p le).mono (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))

end Qwe.Rauzy
