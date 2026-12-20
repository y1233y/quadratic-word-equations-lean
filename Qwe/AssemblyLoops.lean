import Std

/-!
# Deleting circuits between repeated representatives in §6.5

The vertices can be full states with all directed gap labels. A hop
is any directed path satisfying the given bound. Loop deletion joins
paths only at genuinely equal vertices and needs no inverse hop.
-/

namespace Qwe.Rauzy.Assembly

variable {S : Type} {D : S → S → Prop} {x y z : S} {l : List S}

/-- The list specifies the intermediate vertices in order. -/
inductive Hops (D : S → S → Prop) : S → List S → S → Prop where
  | done {x y : S} : D x y → Hops D x [] y
  | via {x y z : S} {l : List S} : D x y → Hops D y l z → Hops D x (y :: l) z

namespace Hops

private theorem tailAt (h : Hops D x l z) (m : y ∈ l) (nd : l.Nodup) :
    ∃ u, (y :: u) ⊆ l ∧ (y :: u).Nodup ∧ Hops D y u z := by
  induction h with
  | done => contradiction
  | @via a b c l _ t ih =>
    rcases List.mem_cons.mp m with rfl | hm
    · exact ⟨_,List.Subset.refl _,nd,t⟩
    · obtain ⟨u,s,n,q⟩ := ih hm (List.nodup_cons.mp nd).2
      exact ⟨u,fun _ m => List.mem_cons_of_mem _ (s m),n,q⟩

/-- If the next representative is already on the shortened tail, keep
    only the part of that tail following its visit to the representative. -/
theorem shorten (h : Hops D x l z) :
    ∃ u, u ⊆ l ∧ u.Nodup ∧ Hops D x u z := by
  induction h with
  | done d => exact ⟨[],List.Subset.refl _,.nil,.done d⟩
  | @via a b c l d _ ih =>
    obtain ⟨v,s,n,q⟩ := ih
    by_cases hm : b ∈ v
    · obtain ⟨u,s',n',q'⟩ := q.tailAt hm n
      exact ⟨b :: u, fun _ m => List.mem_cons_of_mem _ (s (s' m)),n',.via d q'⟩
    · exact ⟨b :: v,List.cons_subset_cons _ s,List.nodup_cons.mpr ⟨hm,n⟩,.via d q⟩

variable {R : Nat → S → S → Prop} {k : Nat}

theorem join (h : Hops (R k) x l z)
    (add : ∀ {a b c i j}, R i a b → R j b c → R (i + j) a c) :
    R ((l.length + 1) * k) x z := by
  induction h with
  | done d => simpa using d
  | via d _ ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact add d ih

/-- At most one representative per member of the fixed pool remains.
    The endpoints add one hop, even when there were no marked states. -/
theorem bounded (h : Hops (R k) x l z) {pool : List S} (sub : l ⊆ pool)
    (add : ∀ {a b c i j}, R i a b → R j b c → R (i + j) a c)
    (mono : ∀ {a b i j}, i ≤ j → R i a b → R j a b) :
    R ((pool.length + 1) * k) x z := by
  obtain ⟨u,s,n,q⟩ := h.shorten
  have le := n.length_le_of_subset (List.Subset.trans s sub)
  exact mono (Nat.mul_le_mul_right k (Nat.succ_le_succ le)) (q.join add)

end Hops

/-- Only the first hop has a smaller budget. This leaves room for the
    return trip from the preceding representative and one boundary step. -/
inductive Front (A D : S → S → Prop) : S → List S → S → Prop where
  | done {x y : S} : A x y → Front A D x [] y
  | via {x y z : S} {l : List S} : A x y → Hops D y l z → Front A D x (y :: l) z

theorem Front.prepend {A : S → S → Prop} (h : Front A D x l z)
    (extend : ∀ t, A x t → D y t) : Hops D y l z := by
  cases h with
  | done d => exact .done (extend _ d)
  | via d t => exact .via (extend _ d) t

end Qwe.Rauzy.Assembly
