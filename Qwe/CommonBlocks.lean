import Qwe.RevBlock
import Qwe.OddBlocks

/-! In the proof of parity under a common expansion (§9.1),
each shifted gap label is replaced by its reference block. The
inversion change from reading it backwards is canceled by the
signs of precisely the hidden occurrences of that gap. -/
namespace Qwe.Rauzy.Parity

variable {M : Nat} {l a : Tag} {F : Nat → Contents} {d : Expansion} {r t : Row}

/-- Which block an individual gap denotes, in either direction. -/
def Reads (d : Expansion) (a : Tag) (F : Nat → Contents) (r : Row) : Prop :=
  ∀ x ∈ r, d.fill x.gap = F (a x.gap) ∨ d.fill x.gap = (F (a x.gap)).rev

def blocks (M : Nat) (l : Tag) (F : Nat → Contents) (i : Nat) :=
  if i < M then [i] else block M l (F (i-M))

def fixedSigns (F : Nat → Contents) (ks : List Nat) :=
  (ks.map fun i => signs (F i).hidden).sum

private theorem fixed_eq {u v : List Nat} (p : u.Perm v) (F : Nat → Contents) :
    fixedSigns F u = fixedSigns F v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [fixedSigns] at ih ⊢; exact ih
  | swap => simp only [fixedSigns,List.map_cons,List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

private theorem blocks_odd (M : Nat) (l : Tag) (F : Nat → Contents) (i : Nat) :
    (blocks M l F i).length % 2 = 1 := by
  unfold blocks
  split
  · rfl
  · rw [block_len]; omega

private theorem orient {z c : Contents} (hl : Stable l) (e : z = c ∨ z = c.rev)
    (nd : (block M l z).Nodup) :
    (block M l z).Perm (block M l c) ∧
      (inv (block M l z) + signs z.hidden) % 2 =
        (inv (block M l c) + signs c.hidden) % 2 := by
  rcases e with rfl | rfl
  · exact ⟨.refl _,rfl⟩
  rw [block_rev M hl] at nd ⊢
  have rev := odd_reverse ((List.reverse_perm _).nodup nd) _ (block_len M l c)
  have sign := signs_rev c
  exact ⟨List.reverse_perm _,by omega⟩

private theorem effect (br : Below M r) (hl : Stable l) (tab : Reads d a F r)
    (nd : (weave M l (expandRow d r)).Nodup) :
    (weave M l (expandRow d r)).Perm ((weave M a r).flatMap (blocks M l F)) ∧
    (inv (weave M l (expandRow d r)) + signs (expandRow d r)) % 2 =
    (inv ((weave M a r).flatMap (blocks M l F)) + signs r + fixedSigns F (tags a r)) % 2 := by
  induction r with
  | nil => exact ⟨.refl _,rfl⟩
  | cons x r ih =>
    have hx := br x.name List.mem_cons_self
    have old : (weave M a (x::r)).flatMap (blocks M l F) =
        x.name :: (block M l (F (a x.gap)) ++ (weave M a r).flatMap (blocks M l F)) := by
      have sep : ¬ M + a x.gap < M := by omega
      simp [weave,blocks,hx,sep]
    have new : weave M l (expandRow d (x::r)) =
        x.name :: (block M l (d.fill x.gap) ++ weave M l (expandRow d r)) := by
      rw [expandRow_cons,weave_append]
      rfl
    rw [new] at nd
    have pair := List.nodup_append.mp (List.nodup_cons.mp nd).2
    obtain ⟨p,ef⟩ := orient hl (tab x List.mem_cons_self) pair.1
    obtain ⟨q,tq⟩ := ih (fun i m => br i (List.mem_cons_of_mem _ m))
      (fun y m => tab y (List.mem_cons_of_mem _ m)) pair.2.1
    have join := inv_append_congr p q
    have head := inv_append_congr (List.Perm.refl [x.name]) (p.append q)
    simp only [List.cons_append,List.nil_append] at head
    have signs_change : signs (expandRow d (x::r)) + signs r =
        signs (expandRow d r) + signs (d.fill x.gap).hidden + signs (x::r) := by
      simp only [signs,expandRow_cons,enlarge,List.countP_append,List.countP_cons]
      omega
    have fixed : fixedSigns F (tags a (x::r)) =
        signs (F (a x.gap)).hidden + fixedSigns F (tags a r) := by
      simp only [fixedSigns,tags,List.map_cons,List.sum_cons]
    rw [new,old,fixed]
    exact ⟨.cons _ (p.append q),by omega⟩

private theorem under (u : List Nat) (i : Nat) (h : i ∈ u) : i ≤ u.sum := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m
      omega

private theorem weave_length (M : Nat) (l : Tag) (r : Row) :
    (weave M l r).length = 2 * r.length := by
  induction r with
  | nil => rfl
  | cons x r ih => rw [weave_cons,List.length_cons,List.length_cons,ih,List.length_cons]; omega

/-- The order of the retained names and of the directed gaps may
change independently. Both expanded lists have the same underlying
items because the common table reads every block in either direction. -/
theorem common_row (hl : Stable l) (hr : Reads d a F r) (ht : Reads d a F t)
    (p : (names r).Perm (names t)) (q : (tags a r).Perm (tags a t))
    (nd : (names r).Nodup) (nt : (tags a r).Nodup)
    (nr : (names (expandRow d r)).Nodup) (gr : (tags l (expandRow d r)).Nodup)
    (nb : (names (expandRow d t)).Nodup) (gb : (tags l (expandRow d t)).Nodup) :
    (weight l (expandRow d r) + weight l (expandRow d t)) % 2 =
    (weight a r + weight a t) % 2 := by
  let M := (names (expandRow d r)).sum + (names (expandRow d t)).sum + 1
  have br : Below M (expandRow d r) := by
    intro i m
    have := under _ i m
    unfold M
    omega
  have bt : Below M (expandRow d t) := by
    intro i m
    have := under _ i m
    unfold M
    omega
  have r' : Below M r := fun i m => br i (names_expandRow d r m)
  have t' : Below M t := fun i m => bt i (names_expandRow d t m)
  have wr := weave_nodup br nr gr
  have wt := weave_nodup bt nb gb
  obtain ⟨er,fr⟩ := effect r' hl hr wr
  obtain ⟨et,ft⟩ := effect t' hl ht wt
  have re := weave_perm (M := M) p q
  have odd := odd_blocks re (weave_nodup r' nd nt) (blocks M l F)
    (fun i _ => blocks_odd M l F i) (er.nodup wr)
  have same := (er.trans ((re.flatMap_right (blocks M l F)).trans et.symm)).length_eq
  rw [weave_length,weave_length] at same
  have small := weave_parity (l := a) r' t' (by simpa [names] using p.length_eq)
  have big := weave_parity (l := l) br bt (by omega)
  have fixed := fixed_eq q F
  unfold weight
  omega

end Qwe.Rauzy.Parity
