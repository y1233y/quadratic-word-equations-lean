import Qwe.ReturnCore

/-! Relative order of two names other than the loser is unchanged.
The moved name goes immediately before a positive winner or immediately
after a negative winner. The winning occurrence itself stays put. -/
namespace Qwe.Rauzy.Return
open Select

structure Layout (s : State) (e : Negative.Event) (t : State) (d : Bool) : Prop where
  diff : e.winner ≠ e.loser
  fixed : row s d = row t d
  first : ∃ l, row s d = e.winner :: l
  initial : ∃ u v, row s (!d) = e.loser :: (u ++ e.winner :: v) ∧
    row t (!d) = u ++ (if e.negWin then e.winner :: e.loser :: v else e.loser :: e.winner :: v)

variable {s t : State} {a : Act} {d b : Bool} {e : Negative.Event} {i j : Nat}

private theorem fact {s t : Negative.State} (m : Negative.Move s e t) :
    Negative.negative s e.winner = e.negWin ∧ Negative.negative t e.winner = e.negWin ∧
    Negative.negative s e.loser = e.negLoser ∧
    Negative.negative t e.loser = (e.negLoser != e.negWin) ∧
    ∃ d : Bool,
      let r := fun (u : Negative.State) (b : Bool) => if b then u.2.names else u.1.names
      e.winner ≠ e.loser ∧ r s d = r t d ∧ (∃ l, r s d = e.winner :: l) ∧
      ∃ u v, r s (!d) = e.loser :: (u ++ e.winner :: v) ∧
        r t (!d) = u ++ (if e.negWin then e.winner :: e.loser :: v else e.loser :: e.winner :: v) := by
  cases m with
  | top h _ =>
    cases h with
    | @pos x y w u v l r diff same =>
      exact ⟨rfl,rfl,rfl,by simp [Negative.event,Negative.negative,same],
        false,diff,rfl,⟨_,rfl⟩,u,v,rfl,by simp [Negative.event,same]⟩
    | @neg x y w u v l r diff neq =>
      exact ⟨rfl,by simp [Negative.event,Negative.negative,diff],rfl,
        by have eq : (l x != r x) = true := by simpa using neq
           simp [Negative.event,Negative.negative,eq],
        false,diff,rfl,⟨_,rfl⟩,u,v,rfl,by simp [Negative.event,neq]⟩
  | bottom h _ =>
    cases h with
    | @pos x y w u v l r diff same =>
      exact ⟨bne_comm,rfl.trans bne_comm,bne_comm,by simp [Negative.event,Negative.negative,same,bne_comm],
        true,diff,rfl,⟨_,rfl⟩,u,v,rfl,by simp [Negative.event,same]⟩
    | @neg x y w u v l r diff neq =>
      exact ⟨bne_comm,by simp [Negative.event,Negative.negative,diff,bne_comm],bne_comm,
        by have eq : (l x != r x) = true := by simpa using neq
           simp [Negative.event,Negative.negative,eq]; cases l y <;> cases r y <;> decide,
        true,diff,rfl,⟨_,rfl⟩,u,v,rfl,by simp [Negative.event,neq]⟩

theorem flags (m : Move s a t) (v : Valid s) :
    Negative.negative (forget s) a.2.winner = a.2.negWin ∧
    Negative.negative (forget t) a.2.winner = a.2.negWin ∧
    Negative.negative (forget s) a.2.loser = a.2.negLoser ∧
    Negative.negative (forget t) a.2.loser = (a.2.negLoser != a.2.negWin) := by
  obtain ⟨h,u,w,z,_⟩ := fact (m.forget v)
  exact ⟨h,u,w,z⟩

theorem layout (m : Move s a t) (v : Valid s) : ∃ d, Layout s a.2 t d := by
  obtain ⟨_,_,_,_,d,h,g,f,z⟩ := fact (m.forget v)
  exact ⟨d,h,g,f,z⟩

theorem mem_step (m : Move s a t) : Mem s i ↔ Mem t i := m.1.order.1.mem_iff

theorem nondist (d b : Bool) : b = d ∨ b = !d := by cases d <;> cases b <;> decide

theorem Layout.winner (l : Layout s e t d) (v : Valid s) : Mem s e.winner := by
  obtain ⟨u,h⟩ := l.first
  apply (member v d).mp
  rw [h]
  exact List.mem_cons_self

theorem Layout.loser (l : Layout s e t d) (v : Valid s) : Mem s e.loser := by
  obtain ⟨u,w,h,_⟩ := l.initial
  apply (member v (!d)).mp
  rw [h]
  exact List.mem_cons_self

theorem Layout.win_head (l : Layout s e t d) : pos t d e.winner = 0 := by
  obtain ⟨_,h⟩ := l.first
  rw [pos,←l.fixed,h,List.idxOf_cons_self]

theorem Layout.lose_head (l : Layout s e t d) : pos s (!d) e.loser = 0 := by
  obtain ⟨_,_,h,_⟩ := l.initial
  rw [pos,h,List.idxOf_cons_self]

theorem Layout.precede (l : Layout s e t d) (v : Valid t) (neg : e.negWin = true) :
    pos t (!d) e.loser = pos t (!d) e.winner + 1 := by
  obtain ⟨u,w,_,h⟩ := l.initial
  rw [ite_eq_left neg] at h
  have nd := nodup v (!d)
  rw [h] at nd
  have miss := (List.nodup_append.mp nd).2.2
  have no : e.winner ∉ u := fun m => miss _ m _ List.mem_cons_self rfl
  have no' : e.loser ∉ u := fun m => miss _ m _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  simp [pos,h,List.idxOf_append,List.idxOf_cons,no,no',l.diff,Nat.add_comm]

theorem Layout.follow (l : Layout s e t d) (v : Valid t) (neg : e.negWin = false) :
    pos t (!d) e.winner = pos t (!d) e.loser + 1 := by
  obtain ⟨u,w,_,h⟩ := l.initial
  simp only [neg,Bool.false_eq_true,ite_false] at h
  have nd := nodup v (!d)
  rw [h] at nd
  have miss := (List.nodup_append.mp nd).2.2
  have no : e.loser ∉ u := fun m => miss _ m _ List.mem_cons_self rfl
  have no' : e.winner ∉ u := fun m => miss _ m _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  simp [pos,h,List.idxOf_append,List.idxOf_cons,no,no',l.diff.symm,Nat.add_comm]

private theorem row_stable {x : Nat} (l r : List Nat) (hi : i ≠ x) (hj : j ≠ x) :
    ((x::(l ++ r)).idxOf i < (x::(l ++ r)).idxOf j) ↔
    ((l ++ x::r).idxOf i < (l ++ x::r).idxOf j) := by
  let k := fun z => z != x
  have eq : (x::(l ++ r)).filter k = (l ++ x::r).filter k := by simp [k]
  rw [←filter_lt (k := k) (by simp [k,hi]) (by simp [k,hj]) _,eq,
       filter_lt (by simp [k,hi]) (by simp [k,hj]) _]

theorem Layout.order (l : Layout s e t d) (b : Bool) (hi : i ≠ e.loser) (hj : j ≠ e.loser) :
    pos s b i < pos s b j ↔ pos t b i < pos t b j := by
  rcases nondist d b with rfl | rfl
  · rw [pos,pos,pos,pos,l.fixed]
  obtain ⟨u,w,z,h⟩ := l.initial
  rw [pos,pos,pos,pos,z,h]
  split
  · simpa using row_stable (u ++ [e.winner]) w hi hj
  · exact row_stable u _ hi hj

theorem Layout.wins (l : Layout s e t d) (i : Nat) : pos s d i = pos t d i := by
  rw [pos,pos,l.fixed]

end Qwe.Rauzy.Return
