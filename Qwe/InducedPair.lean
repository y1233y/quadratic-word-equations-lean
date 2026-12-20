import Qwe.ReturnLong

/-! Input of Lemma 34, independent of a preceding path or an R step.
The order carrier t records U and V with the extra name j at its
insertion position on side r and at the end on the other side.
Restriction to K forgets j and any unused names. Solid.whole is
irreducibility: a nonempty initial set in both orders contains K.
The pair s can have arbitrarily many further names in its gaps. -/
namespace Qwe.Rauzy.Return
open Select

def put (s : State) (q : Nat) (b : Bool) (i : Nat) :=
  if i = q then head s (!b) else i

namespace Induced

structure Orders (t : State) (K : Nat → Prop) (j : Nat) : Prop where
  valid : Valid t
  core : Solid t K
  mark : Mem t j
  fresh : ¬K j

variable {s t : State} {K : Nat → Prop} {j q i u : Nat} {r b : Bool}

theorem Orders.ne (o : Orders t K j) (h : K i) : j ≠ i := fun eq => o.fresh (eq.symm ▸ h)

theorem Orders.diff (o : Orders t K j) (h : K i) (b : Bool) :
    pos t b j ≠ pos t b i :=
  different o.valid b o.mark (o.core.mem _ h) (o.ne h)

/-- The two heads of s play the roles of x and y. The old name q is
replaced in each row by the opposite head. The comparison condition
is precisely the assertion on orders after projecting away other names. -/
structure Diagram (s t : State) (K : Nat → Prop) (r : Bool) (j q : Nat) : Prop where
  valid : Valid s
  distinct : Distinct s
  scope : Irred s ∨ ∀ i, Mem s i →
    i = head s false ∨ i = head s true ∨ i = j ∨ (K i ∧ i ≠ q)
  orders : Orders t K j
  selected : K q
  early : ∃ i, K i ∧ pos t r i < pos t r j
  late : ∃ i, K i ∧ pos t r j < pos t r i
  after : ∀ {i}, K i → pos t (!r) i < pos t (!r) j
  choice : pos t r q < pos t r j ∨ ∃ i, K i ∧ pos t (!r) i < pos t (!r) q
  stays : ∀ {i}, (K i ∨ i = j) → i ≠ q → Mem s i
  head_neg : ∀ b, Neg s (head s b)
  j_neg : Neg s j
  positive : ∀ {i}, K i → i ≠ q → Positive s i
  starts : ∀ b, ∀ {i}, (K i ∨ i = j) → i ≠ q → pos s b (head s b) < pos s b i
  compare : ∀ {b i u}, (K i ∨ i = j) → (K u ∨ u = j) → pos t b i < pos t b u →
    pos s b (put s q b i) < pos s b (put s q b u)

structure Distant (s t : State) (K : Nat → Prop) (r : Bool) (j q : Nat) : Prop
    extends Diagram s t K r j q where
  right : pos t r j < pos t r q
  remote : ∀ i, K i → pos t r i < pos t r j → pos t (!r) i < pos t (!r) q

namespace Diagram
variable (a : Diagram s t K r j q)
include a

theorem j_ne : j ≠ q := a.orders.ne a.selected

omit a in
private theorem in_prefix {l : List Nat} {k : Nat} (nd : l.Nodup) (m : i ∈ l) :
    i ∈ l.take k ↔ l.idxOf i < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro p
    have lt := List.idxOf_lt_length_of_mem m
    exact ⟨_,by omega,List.getElem_idxOf lt⟩

/-- The pair M itself requires no extra irreducibility hypothesis.
Collapse the two heads in a common prefix to q and forget j. This is
a nonempty common prefix of U,V and must contain K. The inserted j
also belongs to the original prefix because it precedes a member of K. -/
theorem start : Proper s := by
  refine ⟨a.valid,a.distinct,?_⟩
  rcases a.scope with full|exactNames
  · exact full
  intro k positive shorter common
  let B := fun i => pos s false i < k
  have eq (i) (mi : Mem s i) (b : Bool) : B i ↔ pos s b i < k := by
    cases b
    · rfl
    · exact (in_prefix a.valid.1 mi).symm.trans (common.mem_iff.trans
        (in_prefix (a.valid.2.nodup a.valid.1) (a.valid.2.mem_iff.mp mi)))
  have memberHead (b : Bool) : Mem s (head s b) := by
    obtain ⟨x,y,l,r,first,second,_⟩ := a.distinct
    change names s.1 = x :: l at first
    change names s.2 = y :: r at second
    apply (member a.valid b).mp
    unfold head
    cases b <;> simp [row,first,second]
  have heads (b : Bool) : B (head s b) := by
    apply (eq _ (memberHead b) b).mpr
    rw [head_zero]
    exact positive
  have sub (i) (hi : K i) (b : Bool) (good : i = q ∨ B i) : pos s b (put s q b i) < k := by
    unfold put
    split
    · exact (eq _ (memberHead _) b).mp (heads _)
    · rename_i ne
      exact (eq _ (a.stays (.inl hi) ne) b).mp (good.resolve_left ne)
  have core : ∀ i, K i → i = q ∨ B i := by
    apply a.orders.core.whole (fun i => i = q ∨ B i) ⟨q,a.selected,.inl rfl⟩
    intro b i u hi hu good lt
    by_cases e : i = q
    · exact .inl e
    have less := a.compare (.inl hi) (.inl hu) lt
    rw [put,ite_eq_right e] at less
    exact .inr ((eq _ (a.stays (.inl hi) e) b).mpr (Nat.lt_trans less (sub u hu b good)))
  have includeJ : B j := by
    obtain ⟨i,hi,lt⟩ := a.late
    have less := a.compare (.inr rfl) (.inl hi) lt
    rw [put,ite_eq_right a.j_ne] at less
    exact (eq _ (a.stays (.inr rfl) a.j_ne) r).mpr (Nat.lt_trans less (sub i hi r (core i hi)))
  have all (i) (mi : Mem s i) : B i := by
    rcases exactNames i mi with rfl|rfl|rfl|⟨hi,ne⟩
    · exact heads _
    · exact heads _
    · exact includeJ
    · exact (core i hi).resolve_left ne
  have short : k < (names s.1).length := by simpa [names] using shorter
  have bad := all _ (List.getElem_mem short)
  change (names s.1).idxOf _ < k at bad
  rw [a.valid.1.idxOf_getElem] at bad
  omega

theorem ordered {u : List Nat} (b : Bool) (sub : ∀ i ∈ u, K i ∨ i = j)
    (order : u.Pairwise (fun i j => pos t b i < pos t b j)) :
    (head s b :: u.map (put s q b)).Pairwise (fun i j => pos s b i < pos s b j) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    unfold put
    split
    · have diff := different a.start.1 b (head_mem a.start b)
        (head_mem a.start (!b)) (mixed a.start b)
      have := head_zero s b
      omega
    · exact a.starts b (sub i hi) (by assumption)
  · apply List.pairwise_map.mpr
    exact order.imp_of_mem fun {i j} hi hj => a.compare (sub i hi) (sub j hj)
end Diagram

/-- A head-preserving projection, in the specified orientation, passing
Definition 31. Membership in the finite table is recorded as well. -/
def Small (s : State) (r : Bool) : Prop :=
  ∃ u v : List Nat, u.length ≤ 5 ∧ u.Perm v ∧ (∀ i ∈ u, Mem s i) ∧
    u.head? = some (head s r) ∧ v.head? = some (head s (!r)) ∧
    u.Pairwise (fun i j => pos s r i < pos s r j) ∧
    v.Pairwise (fun i j => pos s (!r) i < pos s (!r) j) ∧
    Near.code s u v ∈ Local.required ∧ Local.Passes (Near.code s u v)

theorem no_small (h : Clean s) (r : Bool) : ¬Small s r := by
  rintro ⟨u,v,_,pm,mem,x,y,l,k,m,_⟩
  exact h r u v pm mem x y l k m

end Induced
end Qwe.Rauzy.Return
