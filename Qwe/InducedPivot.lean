import Qwe.InducedBack
/-! At the middle of the outward path the four wanted letters are already
visible. The remaining moves restore all signs and gap directions after
two passes. -/
namespace Qwe.Rauzy.Return.Induced
open Signed Chains

theorem retained {l r : Row} {k : Nat → Bool} (nd : (names r).Nodup) (sub : l.Sublist r)
    (ok : ∀ n, k n = true ↔ n ∈ names l) :
    r.filter (fun x => k x.name) = l := by
  have q := sub.filter (fun x => k x.name)
  have eq : l.filter (fun x => k x.name) = l := by
    apply List.filter_eq_self.mpr
    exact fun x hx => (ok _).mpr (List.mem_map_of_mem hx)
  rw [eq] at q
  apply (q.eq_of_length_le ?_).symm
  have b : (names r).filter k ⊆ names l := fun _ h => (ok _).mp (List.mem_filter.mp h).2
  have le := List.Nodup.length_le_of_subset (nd.filter k) b
  simpa [names,List.filter_map,Function.comp_def] using le

theorem visible_aux (x a b y : Key) (g h r q : G) (s t : Row)
    (v : Valid (P x g::s,y.V::t))
    (u : [M a h,b.U,y.U].Sublist s)
    (w : [a.V,M b r,P x q].Sublist t) :
    VisibleP (P x g :: s,y.V :: t) := by
  let k := fun n => decide (n ∈ [x.n,a.n,b.n,y.n])
  let U1 := [P x g,M a h,b.U,y.U]
  let V1 := [y.V,a.V,M b r,P x q]
  have p : U1.Sublist (P x g :: s) := u.cons_cons _
  have p' : V1.Sublist (y.V :: t) := w.cons_cons _
  have eq : restrictTo k (P x g::s,y.V::t) = (U1,V1) := by
    apply Prod.ext
    · exact retained v.1 p (k := k) (fun n => by simp [k,U1,P,M,Key.U,names])
    · exact retained (v.2.nodup v.1) p' (k := k) (fun n => by
        simp [k,V1,P,M,Key.V,names,or_comm,or_left_comm])
  refine ⟨k,⟨_,_,rfl,by simp [k,P]⟩,⟨_,_,rfl,by simp [k,Key.V]⟩,?_⟩
  rw [eq]
  let J : Deck := ⟨fun _ => [],fun i => ⟨i,false,[]⟩⟩
  let K : Deck := ⟨fun _ => [],fun i => match i with
    | 0 => ⟨x.n,x.sign,[]⟩
    | 1 => ⟨a.n,!a.sign,[]⟩
    | 2 => ⟨b.n,b.sign,[]⟩
    | _ => ⟨y.n,y.sign,[]⟩⟩
  have hj : J.expand Marked.P = blank Marked.P := rfl
  have hk : K.expand Marked.P = blank (U1,V1) := by
    rcases a with ⟨_,s,_,_⟩
    cases s <;> rfl
  unfold Bare
  rw [←hj,←hk]
  refine Deck.equiv Marked.P_proper.1 (J.disjoint_of_expanded (s := Marked.P) ?_)
    (K.disjoint_of_expanded (s := Marked.P) ?_) ?_
  · rw [hj,blank_valid]
    exact Marked.P_proper.1
  · rw [hk,blank_valid]
    refine ⟨List.Nodup.sublist (p.map _) v.1,?_⟩
    change [x.n,a.n,b.n,y.n].Perm [y.n,a.n,b.n,x.n]
    exact (List.perm_append_singleton _ [a.n,b.n,y.n]).symm.trans
      (List.perm_middle (l₁ := [a.n,b.n]) (l₂ := [x.n]))
  · intro d c _
    rw [Deck.read_gaps,Deck.read_gaps]


theorem visible_center (x a t y b d z : Key) (l j : List Key)
    (v : Valid (center x a t y b d z l j)) : VisibleP (center x a t y b d z l j) := by
  have aux : ∃ g r, along Key.up a j.reverse t = M a g :: r := by
    cases j.reverse <;> exact ⟨_,_,rfl⟩
  obtain ⟨g,r,hr⟩ := aux
  apply visible_aux y a b z (bar a.up) g (bar y.down) t.down _ _ v
  · rw [hr,List.cons_append]
    exact .cons_cons _ (List.sublist_append_of_sublist_right
      (.cons _ (.cons _ (List.sublist_append_right _ _))))
  · exact .cons_cons _ (List.sublist_append_of_sublist_right
      (.cons _ (List.sublist_append_right _ _)))

end Qwe.Rauzy.Return.Induced
