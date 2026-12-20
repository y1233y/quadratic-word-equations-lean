import Qwe.Endpoint

/-! Removing one common prefix in the tagged system is equivalent
to transferring the losing occurrence before the second winner. -/
namespace Qwe.Endpoint
open Runs
variable {s t f : Pair} {p q : Pads} {w z : List Nat} {i k : Nat} {y : Letter}
    {u v : Row} {labels : List Sym}

theorem twice_perm (e : (flat s).Perm (flat t)) (x : Nat) : twice s x ↔ twice t x := by
  have keep {a b : Word} (perm : a.Perm b) : occ x a = occ x b := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [occ,ih]
    | swap => simp only [occ]; omega
    | trans _ _ a b => exact a.trans b
  unfold twice
  rw [keep (e.map Prod.fst)]

theorem size_perm (e : (flat s).Perm (flat t)) : size (erase s) = size (erase t) := by
  simpa [flat,erase,size] using e.length_eq

theorem swap_perm (s : Pair) : (flat s).Perm (flat s.swap) := List.perm_append_comm

theorem Holds.flip (h : Holds s t p w) : Holds s.swap t.swap p w :=
  ⟨⟨h.1.1,fun j m => (twice_perm (swap_perm s) j).mp (h.1.2 j m)⟩,h.2.2,h.2.1⟩

theorem Clean.change (h : Clean s p) (perm : (flat s).Perm (flat f))
    (two : twice s i) (keep : ∀ a, a ≠ .var i → q a = p a) : Clean f q := by
  refine ⟨fun c => (keep _ (by simp)).trans (h.1 c),?_⟩
  intro j ne
  apply (twice_perm perm j).mp
  by_cases e : j = i
  · exact e.symm ▸ two
  rw [keep _ (by simp [e])] at ne
  exact h.2 _ ne

def block (p : Pads) (y : Letter) := p y.1 ++ [y.2]

private theorem weave (_ne : y.1 ≠ .var i)
    (long : p (.var i) = block q y ++ q (.var i)) (keep : ∀ a, a ≠ .var i → p a = q a)
    (u : Row) : expand p u = expand q (ins i y u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change p a.1 ++ [a.2] ++ expand p u =
      expand q ((if a.1 = .var i then [y,a] else [a]) ++ ins i y u)
    rw [ih]
    by_cases h : a.1 = .var i
    · simp [h,long,expand,block]
    · simp [h,keep _ h,expand]

theorem shift (ne : y.1 ≠ .var i)
    (long : p (.var i) = block q y ++ q (.var i)) (keep : ∀ a, a ≠ .var i → p a = q a)
    (clean : Clean ((.var i,k)::u,y::v) p)
    (new : Clean ((.var i,k)::ins i y u,ins i y v) q) :
    Holds ((.var i,k)::u,y::v) t p (block q y ++ z) ↔
    Holds ((.var i,k)::ins i y u,ins i y v) t q z := by
  have a : expand p ((Sym.var i,k)::u) = block q y ++ expand q ((Sym.var i,k)::ins i y u) := by
    change p (.var i) ++ [k] ++ expand p u = block q y ++ (q (.var i) ++ [k] ++ expand q (ins i y u))
    simp only [long,weave ne long keep,List.append_assoc]
  have b : expand p (y::v) = block q y ++ expand q (ins i y v) := by
    change p y.1 ++ [y.2] ++ expand p v = _
    rw [weave ne long keep,keep _ ne]; rfl
  simp only [Holds,clean,new,true_and,a,b,List.append_assoc,List.append_cancel_left_eq]

private theorem get_prefix {a b c d : List Nat}
    (e : a ++ b = c ++ d) (le : a.length ≤ c.length) : a <+: c := by
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append a b)
      (show c <+: a ++ b by rw [e]; exact List.prefix_append _ _) with h | h
  · exact h
  exact (h.eq_of_length_le le) ▸ List.prefix_refl _

theorem cut {x : Letter} (h : Holds (x::u,y::v) t p w)
    (lt : (p y.1).length < (p x.1).length) (le : (p x.1).length ≤ w.length) :
    ∃ r z, p x.1 = block p y ++ r ∧ w = block p y ++ z := by
  have a : p x.1 ++ ([x.2] ++ expand p u) = w ++ t.1.map Prod.snd :=
    (List.append_assoc ..).symm.trans h.2.1
  have b : block p y ++ expand p v = w ++ t.2.map Prod.snd := h.2.2
  have small : (block p y).length ≤ (p x.1).length := by simp [block]; omega
  have l := get_prefix b (Nat.le_trans small le)
  obtain ⟨z,hz⟩ := l
  obtain ⟨l,hl⟩ := get_prefix a le
  obtain ⟨r,hx⟩ := get_prefix (hz.trans hl.symm) small
  exact ⟨r,z,hx.symm,hz.symm⟩
end Qwe.Endpoint
