import Qwe.RauzyCore
import Qwe.PotentialDefs

/-!
# Common prefix lengths in a fixed set of internal variables (§5.4)

An ordinary move acts on the first common prefix, including the directed
gap following its last occurrence in each row. The restricted path has
the same events. This file also cuts at the first change of prefix lengths.
-/
namespace Qwe.Rauzy

variable {s t u : State} {k i : Nat} {a : Act} {as : List Act}

private theorem names_take (w : Row) (k : Nat) : names (w.take k) = (names w).take k :=
  List.map_take

private theorem distinct_take (d : Distinct s) (hk : 0 < k) : Distinct (s.1.take k,s.2.take k) := by
  obtain ⟨x,y,w,z,tx,by',diff⟩ := d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine ⟨x,y,w.take j,z.take j,?_,?_,diff⟩
  · change names (s.1.take _) = _
    rw [names_take,show names s.1 = _ from tx,List.take_succ_cons]
  · change names (s.2.take _) = _
    rw [names_take,show names s.2 = _ from by',List.take_succ_cons]

private theorem within {x y e : Cell} {w p q : Row}
    (same : e.name = x.name) (nd : (names (y :: (p ++ e::q))).Nodup)
    (hk : 0 < k) (cm : ((names (x::w)).take k).Perm ((names (y :: (p ++ e::q))).take k)) :
    p.length + 2 ≤ k := by
  simp only [names,List.map_cons,List.map_append] at nd cm
  let l := y.name :: names p
  have mem : e.name ∈ (l ++ e.name :: names q).take k := by
    apply cm.mem_iff.mp
    cases k with
    | zero => omega
    | succ j => rw [List.take_succ_cons]; exact List.mem_cons.mpr (.inl same)
  have large : l.length < k := by
    apply Nat.lt_of_not_ge
    intro bound
    rw [List.take_append_of_le_length bound] at mem
    have h : (l ++ e.name :: names q).Nodup := nd
    exact (List.nodup_append.mp h).2.2 _ (List.take_subset _ _ mem)
      e.name (List.mem_cons_self ..) rfl
  simp [l,names] at large
  omega

private theorem cut_pair {x y : Cell} {p q : Row} (enough : p.length + 2 ≤ k) :
    (p ++ x::y::q).take k = p ++ x::y::q.take (k - (p.length + 2)) ∧
    (p ++ x::y::q).drop k = q.drop (k - (p.length + 2)) := by
  let block := p ++ [x,y]
  have len : block.length = p.length + 2 := by simp [block]
  have h : block.length ≤ k := by omega
  rw [show p ++ x::y::q = block ++ q by simp [block],List.take_append,List.drop_append,
    List.take_of_length_le h,List.drop_eq_nil_of_le h,len]
  simp [block]


private theorem cut_head {x y : Cell} {p q : Row} (enough : p.length + 2 ≤ k) :
    (y::(p ++ x::q)).take k = y::(p ++ x::q.take (k - (p.length + 2))) ∧
    (y::(p ++ x::q)).drop k = q.drop (k - (p.length + 2)) := by
  let block := y :: (p ++ [x])
  have len : block.length = p.length + 2 := by simp [block]
  have h : block.length ≤ k := by omega
  rw [show y::(p ++ x::q) = block ++ q by simp [block],List.take_append,List.drop_append,
    List.take_of_length_le h,List.drop_eq_nil_of_le h,len]
  simp [block]

theorem Win.restrict {u v v' : Row} (h : Win u v v') (nd : (names v).Nodup)
    (hk : 0 < k) (cm : Signed.Common (names u) (names v) k) :
    Win (u.take k) (v.take k) (v'.take k) ∧ v.drop k = v'.drop k := by
  cases h with
  | @pos x y g w p q diff =>
    have large := within (x := x) (e := ⟨x.name,x.sign,g⟩) (w := w) rfl nd hk cm
    rw [(cut_pair large).1,(cut_pair large).2,(cut_head large).1,(cut_head large).2]
    cases k with
    | zero => omega
    | succ k => exact ⟨.pos diff,rfl⟩
  | @neg x y g w p q diff =>
    have large := within (x := x) (e := ⟨x.name,!x.sign,g⟩) (w := w) rfl nd hk cm
    rw [(cut_pair large).1,(cut_pair large).2,(cut_head large).1,(cut_head large).2]
    cases k with
    | zero => omega
    | succ k => exact ⟨.neg diff,rfl⟩

private theorem sign_take {u : Row} (nd : (names u).Nodup) (m : i ∈ (names u).take k) :
    signAt (u.take k) i = signAt u i := by
  rw [← names_take] at m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact (signAt_mem (by rw [names_take]; exact nd.take) hx).trans
    (signAt_mem nd (List.take_subset _ _ hx)).symm

private theorem head_take {u : List Nat} (nonempty : u ≠ []) (hk : 0 < k) :
    (u.take k).headD 0 = u.headD 0 ∧ u.headD 0 ∈ u.take k := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  cases k with
  | zero => omega
  | succ j => exact ⟨rfl,List.mem_cons_self ..⟩

private theorem event_take (v : Valid s) (d : Distinct s) (hk : 0 < k)
    (cm : Signed.Common (names s.1) (names s.2) k) (b : Bool) :
    event (s.1.take k,s.2.take k) b = event s b := by
  obtain ⟨x,y,u,w,e,f,_⟩ := d
  have n1 : names s.1 ≠ [] := by rw [show names s.1 = _ from e]; simp
  have n2 : names s.2 ≠ [] := by rw [show names s.2 = _ from f]; simp
  obtain ⟨a,c⟩ := head_take n1 hk
  obtain ⟨b',h⟩ := head_take n2 hk
  have l := sign_take v.1 c
  have r := sign_take (v.2.nodup v.1) h
  have l' := sign_take v.1 (List.Perm.mem_iff cm |>.mpr h)
  have r' := sign_take (v.2.nodup v.1) (List.Perm.mem_iff cm |>.mp c)
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,event,Negative.event,names_take,a,b',l,r,l',r']


theorem Move.restrict (h : Move s a t) (v : Valid s) (d : Distinct s)
    (hk : 0 < k) (cm : Signed.Common (names s.1) (names s.2) k) :
    Move (s.1.take k,s.2.take k) a (t.1.take k,t.2.take k) ∧
      s.1.drop k = t.1.drop k ∧ s.2.drop k = t.2.drop k := by
  have ev := h.2.trans (event_take v d hk cm a.1).symm
  rcases a with ⟨b,e⟩
  have turn : Turn s b t := h.1
  cases turn with
  | top w ok =>
    obtain ⟨win,tail⟩ := w.restrict (v.2.nodup v.1) hk cm
    exact ⟨⟨.top win (distinct_take ok hk),ev⟩,rfl,tail⟩
  | bottom w ok =>
    obtain ⟨win,tail⟩ := w.restrict v.1 hk (List.Perm.symm cm)
    exact ⟨⟨.bottom win (distinct_take ok hk),ev⟩,tail,rfl⟩

/-- Events, including the signs of both head names, are identical on
the restricted path. The suffix cells with all of their gaps stay put. -/
theorem Path.restrict_same (p : Path s as t) (v : Valid s) (d : Distinct s)
    (hk : 0 < k) (cm : Signed.Common (names s.1) (names s.2) k) :
    Path (s.1.take k,s.2.take k) as (t.1.take k,t.2.take k) ∧
      s.1.drop k = t.1.drop k ∧ s.2.drop k = t.2.drop k := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨m,e,f⟩ := h.restrict v d hk cm
    obtain ⟨r,i,j⟩ := ih (h.valid v) h.distinct (h.common v hk cm)
    exact ⟨.cons m r,e.trans i,f.trans j⟩

theorem Path.restrict (p : Path s as t) (v : Valid s) (d : Distinct s)
    (hk : 0 < k) (_cap : k ≤ s.1.length) (cm : Signed.Common (names s.1) (names s.2) k) :
    ∃ bs, Path (s.1.take k,s.2.take k) bs (t.1.take k,t.2.take k) ∧
      s.1.drop k = t.1.drop k ∧ s.2.drop k = t.2.drop k :=
  ⟨as,p.restrict_same v d hk cm⟩

def Stable (s t : State) : Prop :=
  ∀ k, 0 < k → k ≤ s.1.length → Signed.Common (names t.1) (names t.2) k →
    Signed.Common (names s.1) (names s.2) k

theorem Stable.refl (s : State) : Stable s s := fun _ _ _ h => h

theorem Stable.trans (h : Stable s t) (g : Stable t u) (len : s.1.length = t.1.length) :
    Stable s u := fun k hk cap cm => h k hk cap (g k hk (len ▸ cap) cm)


/-- Split the original word of actions at its first step creating a
new common prefix length, if there is one. -/
theorem Path.splitCommon_exact (p : Path s as t) (v : Valid s) :
    Stable s t ∨ ∃ u w bs cs a, as = bs ++ a :: cs ∧
      Path s bs u ∧ Move u a w ∧ Path w cs t ∧ Stable s u ∧
      ∃ k, 0 < k ∧ k ≤ u.1.length ∧ ¬ Signed.Common (names u.1) (names u.2) k ∧
        Signed.Common (names w.1) (names w.2) k := by
  induction p with
  | nil => exact .inl (.refl _)
  | @cons s u t a as h p ih =>
    by_cases keep : Stable s u
    · have len : s.1.length = u.1.length := (Path.cons h (.nil _)).length
      rcases ih (h.valid v) with still | ⟨l,w,bs,cs,b,e,q,f,r,g,k⟩
      · exact .inl (keep.trans still len)
      · exact .inr ⟨l,w,a::bs,cs,b,congrArg (List.cons a) e,
          .cons h q,f,r,keep.trans g len,k⟩
    · simp only [Stable,Classical.not_forall] at keep
      obtain ⟨k,hk,cap,after,before⟩ := keep
      exact .inr ⟨s,u,[],as,a,rfl,.nil s,h,p,.refl _,k,hk,cap,before,after⟩

theorem Path.splitCommon (p : Path s as t) (v : Valid s) :
    Stable s t ∨ ∃ u w bs cs a, Path s bs u ∧ Move u a w ∧ Path w cs t ∧ Stable s u ∧
      ∃ k, 0 < k ∧ k ≤ u.1.length ∧ ¬ Signed.Common (names u.1) (names u.2) k ∧
        Signed.Common (names w.1) (names w.2) k := by
  rcases p.splitCommon_exact v with h | ⟨u,w,bs,cs,a,_,r⟩
  · exact .inl h
  · exact .inr ⟨u,w,bs,cs,a,r⟩

end Qwe.Rauzy
