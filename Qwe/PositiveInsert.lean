import Qwe.PositiveSlot
import Qwe.PositiveContraction

/-! Deleting a fixed name always admits a common inverse for the
two rows if its preceding slot is fixed. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l : Nat} {u v w z a b c d r s t : Row}

def ins (p x : Nat) (u : Row) := u.flatMap fun i => if i = p then [i,x] else [i]

theorem ins_none (x : Nat) (miss : p ∉ u) : ins p x u = u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp at miss
    have e := ih miss.2
    simpa [ins,Ne.symm miss.1] using e

theorem Walk.insert (path : Walk k u v w z) (p q x : Nat) :
    Walk k (ins p x u) (ins q x v) (ins p x w) (ins q x z) := by
  induction path with
  | stay => exact .stay
  | top i t a b c =>
    by_cases ip : i = p <;> by_cases iq : i = q
    · subst p q; simpa [ins] using
        Walk.top i (x::ins i x t) (ins i x a) (ins i x b) (x::ins i x c)
    · subst p; simpa [ins,iq] using Walk.top i (x::ins i x t) (ins q x a) (ins q x b) (ins q x c)
    · subst q; simpa [ins,ip] using Walk.top i (ins p x t) (ins i x a) (ins i x b) (x::ins i x c)
    · simpa [ins,ip,iq] using Walk.top i (ins p x t) (ins q x a) (ins q x b) (ins q x c)
  | bottom i t a b c =>
    by_cases ip : i = p <;> by_cases iq : i = q
    · subst p q; simpa [ins] using
        Walk.bottom i (x::ins i x t) (ins i x a) (ins i x b) (x::ins i x c)
    · subst p; simpa [ins,iq] using Walk.bottom i (ins q x t) (ins i x a) (ins i x b) (x::ins i x c)
    · subst q; simpa [ins,ip] using Walk.bottom i (x::ins i x t) (ins p x a) (ins p x b) (ins p x c)
    · simpa [ins,ip,iq] using Walk.bottom i (ins q x t) (ins p x a) (ins p x b) (ins p x c)
  | join _ _ l r => exact (l.join r)

theorem cut_ins (nd : u.Nodup) (e : after p u = some x) : ins p x (cut x u) = u := by
  obtain ⟨a,b,rfl⟩ := after_decompose e
  obtain ⟨_,nd',fresh⟩ := List.nodup_append.mp nd
  have no : p ∉ a := fun m => fresh _ m _ List.mem_cons_self rfl
  have xo : x ∉ a := fun m => fresh _ m _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  obtain ⟨ne,miss⟩ := List.nodup_cons.mp nd'
  have pa := ins_none x no
  have pb := ins_none x (p := p) (u := b) (fun m => ne (List.mem_cons_of_mem _ m))
  have ca := cut_skip x a xo
  have cb := cut_skip x b (List.nodup_cons.mp miss).1
  have px : p ≠ x := fun h => ne (h ▸ List.mem_cons_self)
  unfold ins at pa pb ⊢
  unfold cut at ca cb ⊢
  simp [pa,pb,ca,cb,px]

theorem ins_head (p x : Nat) (u : Row) : (ins p x u).head? = u.head? := by
  cases u with
  | nil => rfl
  | cons i u => by_cases h : i = p <;> simp [ins,h]

def offset (p x i : Nat) := if i = p then x else i

theorem ins_after (miss : x ∉ u) (ne : i ≠ x) (p : Nat) :
    after (offset p x i) (ins p x u) = after i u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨nj,nu⟩ := not_or.mp (mt List.mem_cons.mpr miss)
    by_cases hit : j = p
    · subst j
      have e : ins p x (p::u) = p::x::ins p x u := by simp [ins]
      rw [e]
      by_cases ip : i = p
      · subst i
        simp [offset,after,ne,ins_head]
      · simp [after,offset,ip,Ne.symm ip,Ne.symm ne] at ih ⊢
        exact ih nu
    · have e : ins p x (j::u) = j::ins p x u := by simp [ins,hit]
      rw [e]
      have eq : j = offset p x i ↔ j = i := by
        by_cases ip : i = p
        · simp [offset,ip,hit,Ne.symm nj]
        · simp [offset,ip]
      simp only [after,ins_head,eq,ih nu]

theorem Slot.miss_left (h : Slot u (q::v) i j) (miss : i ∉ u) : False := by
  rcases h with ⟨x,e,_⟩|⟨e,_⟩
  · exact miss (after_mem e).1
  · exact miss (after_mem (y := q) e).1

theorem ins_slot (mx : x ∉ u) (nx : x ∉ v) (ix : i ≠ x) (jx : j ≠ x) (p q : Nat) :
    Slot (ins p x u) (ins q x v) (offset p x i) (offset q x j) ↔ Slot u v i j := by
  unfold Slot; rw [ins_after mx ix,ins_after nx jx,ins_head,ins_head]

end Qwe.Rauzy.Plain
