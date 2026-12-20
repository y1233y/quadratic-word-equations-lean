import Qwe.BackLinks

/-!
# Recovering both rows in §4.4

An edge walk beginning at the explicit left edge defines each variable
image. Its two endpoint walks read identical letters, and the final
edge is the explicit right edge for the same name. The vertex successor
then takes each occurrence to the next occurrence in its own row.
-/

namespace Qwe.Dual

open Qwe.Recover

namespace Net

variable {r : Rows} {xs : List Nat} (n : Net r xs)

def edgeLetter (e : Nat) := n.lab (n.tip e false)

noncomputable def recovered : Val :=
  fun x => (route n.arrows.links (n.beginE x)).map n.edgeLetter

private theorem follow {es : List Nat} {a x : Nat} (b : Bool)
    (ma : a ∈ n.E) (nm : n.name a = x) (h : Finished n.arrows.links (some a) es) :
    Block n.vertices.links n.lab (some (n.tip a b)) (es.map n.edgeLetter)
      (n.vertices.links.next (n.tip (n.endE x) b)) := by
  induction es generalizing a with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨rfl,t⟩ := (show a = e ∧ Finished n.arrows.links (n.arrows.links.next a) es from h)
    have lit : n.edgeLetter a = n.lab (n.tip a b) := by
      cases b
      · rfl
      · exact n.same a ma
    rw [List.map_cons, lit]
    apply Block.cons
    cases step : n.arrows.links.next a with
    | none =>
      have exit : a ∈ xs.map n.endE := n.arrows.exit ma step
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp exit
      rw [← ey, (n.var y hy).2.1] at nm
      subst y
      rw [step] at t
      cases es with
      | nil => rw [ey]; exact .nil _
      | cons => contradiction
    | some a' =>
      have m := n.arrows.go.mp step
      obtain ⟨eq,inc⟩ := n.hit _ m
      rw [n.vertices.go.mpr (inc b)]
      rw [step] at t
      exact ih (n.arrows.links.closed ma step) (eq.symm.trans nm) t

private theorem piece (vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs)
    (a : Occ) (ha : a ∈ marks r) :
    Block n.vertices.links n.lab (some (n.beginV a)) (image n.recovered (untag a))
      (n.vertices.links.next (n.endV a)) := by
  cases a with
  | inl c =>
    obtain ⟨eq,h⟩ := n.con c ha
    change Block _ _ _ [c.1] _
    rw [← h, ← eq]
    exact .cons (.nil _)
  | inr v =>
    obtain ⟨x,b⟩ := v
    have hx := vars x b ha
    have src := n.arrows.source (a := n.beginE x) (List.mem_map_of_mem hx)
    obtain ⟨nm,_,tips⟩ := n.var x hx
    have p := n.follow b src.1 nm (terminates src)
    rw [(tips b).1, (tips b).2] at p
    exact p

theorem row (vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs)
    (u : List Occ) (ne : u ≠ []) (m : u ⊆ marks r) (hj : seams u ⊆ joints r)
    (last : n.endsAt u ∈ n.vertices.exits) :
    Reads n.vertices.links n.lab n.recovered (some (n.starts u)) (u.map untag) := by
  cases u with
  | nil => contradiction
  | cons a u =>
    clear ne
    induction u generalizing a with
    | nil =>
      refine .cons (n.piece vars a (m (by simp))) ?_
      rw [n.vertices.stop (a := n.endV a) last]
      exact .nil
    | cons b u ih =>
      refine .cons (n.piece vars a (m (by simp))) ?_
      have link := n.join (a,b) (hj (by simp [seams]))
      rw [n.vertices.go.mpr link]
      apply ih (a := b)
      · exact fun _ hx => m (List.mem_cons_of_mem _ hx)
      · exact fun _ hx => hj (List.mem_cons_of_mem _ hx)
      · have e : n.endsAt (a :: b :: u) = n.endsAt (b :: u) := by
          cases h : u.reverse <;> simp [endsAt,List.reverse_cons,h]
        rwa [e] at last

theorem routes (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs) :
    Routed n.vertices.links n.lab n.recovered (forget r) n.vertices.entries := by
  suffices ∀ t : Rows, t ⊆ r → (t.map (fun e => n.starts e.1)).Nodup →
      Routed n.vertices.links n.lab n.recovered (forget t) (t.map (fun e => n.starts e.1)) from
    this r (List.Subset.refl _) n.vertices.distinct
  intro t
  induction t with
  | nil => exact fun _ _ => .nil
  | cons e t ih =>
    intro sub nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have he := sub (List.mem_cons_self (a := e) (l := t))
    have src := n.vertices.source (a := n.starts e.1) (List.mem_map_of_mem he)
    have fin : n.endsAt e.1 ∈ n.vertices.exits :=
      List.mem_map_of_mem (f := fun q => n.endsAt q.1) he
    refine .cons src fresh ?_ ?_ (ih (fun _ a => sub (List.mem_cons_of_mem _ a)) tail)
    · exact n.row vars e.1 (ne e he).1
        (fun _ h => List.mem_flatMap.mpr ⟨e,he,List.mem_append_left _ h⟩)
        (fun _ h => List.mem_flatMap.mpr ⟨e,he,List.mem_append_left _ h⟩) fin
    · have s : n.starts e.1 = n.starts e.2 := n.start e he
      have t : n.endsAt e.1 = n.endsAt e.2 := n.stop e he
      change Reads _ _ _ (some (n.starts e.1)) _
      rw [s]
      exact n.row vars e.2 (ne e he).2
        (fun _ h => List.mem_flatMap.mpr ⟨e,he,List.mem_append_right _ h⟩)
        (fun _ h => List.mem_flatMap.mpr ⟨e,he,List.mem_append_right _ h⟩) (t ▸ fin)

end Net

theorem net_solution {r : Rows} {xs : List Nat} (n : Net r xs)
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs) :
    ∃ h, sysSolves h (forget r) ∧ common h (forget r) ≤ n.V.length :=
  ⟨n.recovered, Recover.recover (n.routes ne vars)⟩

end Qwe.Dual
