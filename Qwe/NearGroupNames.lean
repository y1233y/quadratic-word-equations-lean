import Qwe.NearGroupOrder

/-! The same letters occur in corresponding sections. For each of
the three middle sections they occur in the opposite order. -/
namespace Qwe.Rauzy.Near.Sections
open Select Promote
variable {s : State} {i j k l x y : Nat}

theorem mem_up (h : k ≤ 5) : x ∈ up s i j k ↔ Slot s i j k x := by
  rw [up,mem_block]
  by_cases ex : x = X s
  · simp [upRank,Slot,Other,ex]
  by_cases ey : x = Y s
  · have no : 7 ≠ k + 1 := by omega
    subst x; simp [upRank,Slot,Other,ex,no]
  simp [upRank,ex,ey,Slot,Other,Mem]

theorem mem_dn (v : Proper s) (h : k ≤ 5) : x ∈ dn s i j k ↔ Slot s i j k x := by
  rw [dn,mem_block,←v.1.2.mem_iff]
  by_cases ex : x = Y s
  · simp [dnRank,Slot,Other,ex]
  by_cases ey : x = X s
  · have no : 7 ≠ lower k + 1 := by unfold lower; split; decide; split <;> omega
    subst x; simp [dnRank,Slot,Other,ex,no]
  have eq : lower (band s i j x) = lower k ↔ band s i j x = k := by unfold lower; grind
  simp [dnRank,ex,ey,Slot,Other,Mem,eq]

private theorem unique {a : List Nat} (nd : a.Nodup) (m : x ∈ a)
    (hit : ∀ y ∈ a, y = x) : a = [x] := by
  cases a with
  | nil => contradiction
  | cons i a =>
    have e := hit _ List.mem_cons_self
    subst i
    cases a with
    | nil => rfl
    | cons j a =>
      have eq := hit j (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

namespace Layout

theorem singleton (a : Layout s i j) (h : k ≤ 5) (m : Slot s i j k x)
    (all : ∀ y, Slot s i j k y → y = x) :
    up s i j k = [x] ∧ dn s i j k = [x] := by
  constructor
  · exact unique (a.ok.1.1.filter _) ((mem_up h).mpr m) (fun y n => all y ((mem_up h).mp n))
  · exact unique ((a.ok.1.2.nodup a.ok.1.1).filter _) ((mem_dn a.ok h).mpr m)
      (fun y n => all y ((mem_dn a.ok h).mp n))

theorem marker (a : Layout s i j) :
    dn s i j 0 = up s i j 0 ∧
      (up s i j 0 = [] ∨ ∃ x, up s i j 0 = [x] ∧ Slot s i j 0 x) := by
  by_cases e : up s i j 0 = []
  · have bot : dn s i j 0 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y m
      have n : y ∈ up s i j 0 := (mem_up (by decide)).mpr ((mem_dn a.ok (by decide)).mp m)
      rw [e] at n; contradiction
    exact ⟨bot.trans e.symm,.inl e⟩
  obtain ⟨x,u,h⟩ := List.exists_cons_of_ne_nil e
  have m : Slot s i j 0 x := (mem_up (by decide)).mp (by rw [h]; simp)
  obtain ⟨p,q⟩ := a.singleton (by decide) m (fun y n => a.ord.2.2.1 y x n m)
  exact ⟨q.trans p.symm,.inr ⟨x,p,m⟩⟩

theorem opposite (a : Layout s i j) (h : Middle k) : dn s i j k = (up s i j k).reverse := by
  have small : k ≤ 5 := by unfold Middle at h; omega
  apply reverse a.ok.1.1 (a.ok.1.2.nodup a.ok.1.1) List.filter_sublist List.filter_sublist
  · intro x; exact (mem_up small).trans (mem_dn a.ok small).symm
  · intro x mx y my e
    exact a.ord.2.2.2.2.2 k x y h ((mem_up small).mp mx) ((mem_up small).mp my) e

theorem names_top (a : Layout s i j) :
    names s.1 = X s :: (up s i j 0 ++ up s i j 1 ++
      i :: (up s i j 3 ++ j :: (up s i j 5 ++ [Y s]))) := by
  have left : Slot s i j 2 i := ⟨a.sh.one.1,by simp [band]⟩
  have right : Slot s i j 4 j := ⟨a.sh.two.1,by simp [band,Ne.symm a.sh.ne]⟩
  have l := a.singleton (by decide) left a.ord.2.2.2.1
  have r := a.singleton (by decide) right a.ord.2.2.2.2.1
  simpa [l.1,r.1] using a.top

theorem names_bottom (a : Layout s i j) :
    names s.2 = Y s :: (up s i j 0 ++ (up s i j 5).reverse ++
      i :: ((up s i j 3).reverse ++ j :: ((up s i j 1).reverse ++ [X s]))) := by
  have left : Slot s i j 2 i := ⟨a.sh.one.1,by simp [band]⟩
  have right : Slot s i j 4 j := ⟨a.sh.two.1,by simp [band,Ne.symm a.sh.ne]⟩
  have l := a.singleton (by decide) left a.ord.2.2.2.1
  have r := a.singleton (by decide) right a.ord.2.2.2.2.1
  simpa [l.2,r.2,a.marker.1,a.opposite (k := 1) (.inl rfl),
    a.opposite (k := 3) (.inr (.inl rfl)),a.opposite (k := 5) (.inr (.inr rfl))] using a.bottom

end Layout
end Qwe.Rauzy.Near.Sections
