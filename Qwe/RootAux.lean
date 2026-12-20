import Qwe.RootEdge
import Qwe.MatchingCycle

/-! Auxiliary edges in a displayed pair. Outside the root, the common
start and the two head ends, the two auxiliary matchings agree. -/
namespace Qwe.Rauzy.Diagram
namespace Trace

variable {F : Frame} {m : Place} {s : State} {x y : Point} {b : Bool}

def origin (F : Frame) (m : Place) (s : State) := initial m F.root s.1
def tip (F : Frame) (m : Place) (s : State) (b : Bool) := front m F.root (side s b)
def G (F : Frame) (b : Bool) := partner (endpoints (F.row b))
def A (F : Frame) (m : Place) (s : State) (b : Bool) :=
  partner (auxiliary m F.root (side s b))

theorem nonempty (d : Distinct s) (b : Bool) : side s b ≠ [] := by
  obtain ⟨i,j,u,v,p,q,_⟩ := d
  change names s.1 = _ at p
  change names s.2 = _ at q
  cases b
  · intro h
    change s.1 = [] at h
    rw [h] at p
    contradiction
  · intro h
    change s.2 = [] at h
    rw [h] at q
    contradiction

theorem opposed (d : Distinct s) (b : Bool) :
    ∃ x y u v, side s b = x::u ∧ side s (!b) = y::v ∧ x.name ≠ y.name := by
  obtain ⟨i,j,w,z,p,q,ne⟩ := d
  rcases s with ⟨u,v⟩
  cases u with
  | nil => contradiction
  | cons x u =>
    cases v with
    | nil => contradiction
    | cons y v =>
      have n : x.name ≠ y.name :=
        fun e => ne ((List.cons.inj p).1.symm.trans (e.trans (List.cons.inj q).1))
      cases b
      · exact ⟨x,y,u,v,rfl,rfl,n⟩
      · exact ⟨y,x,v,u,rfl,rfl,n.symm⟩

theorem order (v : Valid s) (b : Bool) :
    (names (side s b)).Perm (names (side s (!b))) := by
  cases b
  · exact v.2
  · exact v.2.symm

theorem first (d : Displays F m s) (b : Bool) :
    initial m F.root (side s b) = origin F m s := by
  cases b
  · rfl
  · exact d.meet.symm

structure Good (F : Frame) (m : Place) (s : State) : Prop where
  reg : Regular F
  dis : Displays F m s
  v : Valid s
  d : Distinct s

namespace Good

theorem aux (h : Good F m s) (b : Bool) :
    Perfect F.points (auxiliary m F.root (side s b)) :=
  h.dis.aux_perfect h.reg b (nonempty h.d b)

theorem gaps (h : Good F m s) (b : Bool) :
    Perfect F.points (endpoints (F.row b)) := h.dis.gap_perfect h.reg b

theorem head_pair (h : Good F m s) (b : Bool) :
    (origin F m s, tip F m s (!b)) ∈ pairs m (side s b).tail := by
  obtain ⟨x,y,u,v,hx,hy,ne⟩ := opposed h.d b
  have p := order h.v b
  rw [hx,hy] at p
  have mem : y.name ∈ names u :=
    (List.mem_cons.mp (show y.name ∈ names (x::u) from p.mem_iff.mpr List.mem_cons_self)).resolve_left ne.symm
  rw [←first h.dis (!b),tip,hx,hy]
  apply List.mem_flatMap.mpr
  refine ⟨y.name,mem,?_⟩
  cases flag : y.sign <;> simp [initial,front,entry,exit,mates,flag]

theorem head_member (h : Good F m s) (b : Bool) :
    (origin F m s, tip F m s (!b)) ∈ auxiliary m F.root (side s b) :=
  List.mem_append_right _ (h.head_pair b)

theorem own (h : Good F m s) (b : Bool) : A F m s b F.root = tip F m s b :=
  (h.aux b).get List.mem_cons_self

theorem other (h : Good F m s) (b : Bool) :
    A F m s b (origin F m s) = tip F m s (!b) :=
  (h.aux b).get (h.head_member b)

theorem origin_mem (h : Good F m s) : origin F m s ∈ F.points :=
  (h.aux false).support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) (h.head_member false))

theorem tip_mem (h : Good F m s) (b : Bool) : tip F m s b ∈ F.points :=
  (h.aux b).support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst)
    (show (tip F m s b,F.root) ∈ auxiliary m F.root (side s b) from
      List.mem_cons_of_mem _ List.mem_cons_self))

theorem tip_ne (h : Good F m s) (b : Bool) : tip F m s b ≠ F.root :=
  ((h.aux b).paired (x := F.root) (y := tip F m s b) List.mem_cons_self).1.symm

theorem tip_ne_origin (h : Good F m s) (b : Bool) : tip F m s b ≠ origin F m s := by
  have ne := ((h.aux (!b)).paired (h.head_member (!b))).1.symm
  simpa using ne

theorem orig_ne (h : Good F m s) : origin F m s ≠ F.root := by
  have mem := h.head_pair false
  have nd := (h.aux false).nd
  rw [auxiliary,List.map_append,List.nodup_append] at nd
  exact fun eq => nd.2.2 _ List.mem_cons_self _
    (List.mem_map_of_mem (f := Prod.fst) mem) eq.symm

theorem aux_closed (h : Good F m s) (b : Bool) (hx : x ∈ F.points) :
    A F m s b x ∈ F.points ∧ A F m s b x ≠ x ∧ A F m s b (A F m s b x) = x :=
  (h.aux b).closed hx

theorem gap_closed (h : Good F m s) (b : Bool) (hx : x ∈ F.points) :
    G F b x ∈ F.points ∧ G F b x ≠ x ∧ G F b (G F b x) = x :=
  (h.gaps b).closed hx

theorem agree (h : Good F m s) (b : Bool) (hx : x ∈ F.points)
    (nz : x ≠ F.root) (nh : x ≠ origin F m s)
    (free : ∀ j, x ≠ tip F m s j) : A F m s (!b) x = A F m s b x := by
  obtain ⟨⟨p,q⟩,mem,rfl⟩ := List.mem_map.mp ((h.aux b).support.mem_iff.mpr hx)
  change A F m s (!b) p = A F m s b p
  have own : A F m s b p = q := (h.aux b).get mem
  rw [own]
  apply (h.aux (!b)).get
  rcases List.mem_append.mp mem with special | pair
  · change (p,q) ∈ [(F.root,tip F m s b),(tip F m s b,F.root)] at special
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at special
    rcases special with h|h
    · exact False.elim (nz h.1)
    · exact False.elim (free b h.1)
  · obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp pair
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨i,?_,e⟩
    obtain ⟨c,k,u,v,hc,hk,_⟩ := opposed h.d b
    have all := order h.v b
    rw [hc,hk] at all
    rw [hc] at hi
    rw [hk]
    have on : i ∈ names (k::v) := all.mem_iff.mp (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp on with rfl | hm
    · have h₁ := first h.dis (!b)
      rw [hk] at h₁
      have h₂ := free (!b)
      change p ≠ front m F.root (side s (!b)) at h₂
      rw [hk] at h₂
      change p ≠ origin F m s at nh
      rw [← h₁] at nh
      simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
      cases sk : k.sign <;> simp only [initial,front,entry,exit,sk,Bool.not_false,Bool.not_true] at nh h₂ <;>
        grind
    · exact hm

private theorem outside {u v : Point} {l : List Point}
    (h : Good F m s) (b : Bool) (K : Point → Prop)
    (walk : Alternates (endpoints (F.row b)) (auxiliary m F.root (side s b)) u l v)
    (ge : ∀ x, K x → K (G F b x)) (ae : ∀ x, K x → K (A F m s b x))
    (miss : ¬K u) : ∀ x ∈ l, ¬K x := by
  induction walk with
  | done => simp
  | @step a b' c _ _ g a' _ ih =>
    have g' : G F b b' = a := (h.gaps b).get ((h.gaps b).paired g).2
    have a'' : A F m s b c = b' := (h.aux b).get ((h.aux b).paired a').2
    have nb : ¬K b' := fun he => miss (g' ▸ ge _ he)
    have nc : ¬K c := fun he => nb (a'' ▸ ae _ he)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact miss
    rcases List.mem_cons.mp hx with rfl|hx
    · exact nb
    · exact ih nc _ hx

theorem no_trap (h : Good F m s) (b : Bool) (K : Point → Prop)
    (ge : ∀ x, K x → K (G F b x)) (ae : ∀ x, K x → K (A F m s b x))
    (miss : ¬K F.root) (inside : K (origin F m s)) : False := by
  obtain ⟨l,_,p,w⟩ := h.dis.cycle h.reg b (nonempty h.d b)
  have back : A F m s b (tip F m s b) = F.root :=
    (h.aux b).get (List.mem_cons_of_mem _ List.mem_cons_self)
  have no : ¬K (tip F m s b) := fun he => miss (back ▸ ae _ he)
  exact h.outside b K w ge ae no _ (p.mem_iff.mpr h.origin_mem) inside

end Good
end Trace
end Qwe.Rauzy.Diagram
