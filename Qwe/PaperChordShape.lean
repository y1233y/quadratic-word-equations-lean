import Qwe.PaperChordFilter
import Qwe.Cleared
import Qwe.PromoteProject
import Qwe.PromoteShape
/-! An actual visible P with empty tails has the six blocks used by
the expanded traversal. Signs of all auxiliary variables are arbitrary. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote
variable {i j : Nat} {s : State} {x y : Cell} {w : Row}

private theorem middle (m : i ∈ names (x::(w ++ [y])))
    (e : i ≠ x.name) (d : i ≠ y.name) : i ∈ names w := by
  simpa [names,e,d] using m

private theorem cut_two (nd : (names (x::(w ++ [y]))).Nodup)
    (mi : i ∈ names w) (mj : j ∈ names w)
    (lt : (names (x::(w ++ [y]))).idxOf i < (names (x::(w ++ [y]))).idxOf j) :
    ∃ u a v b r, w = u ++ a :: (v ++ b::r) ∧ a.name = i ∧ b.name = j := by
  rw [show names (x::(w ++ [y])) = x.name :: (names w ++ [y.name]) by simp [names]] at nd
  have hd : (names w).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp nd).2).1
  have fresh := (List.nodup_cons.mp nd).1
  have xi : x.name ≠ i := fun e => fresh (List.mem_append_left _ (e.symm ▸ mi))
  have xj : x.name ≠ j := fun e => fresh (List.mem_append_left _ (e.symm ▸ mj))
  have ord : (names w).idxOf i < (names w).idxOf j := by
    rw [show names (x::(w ++ [y])) = x.name :: (names w ++ [y.name]) by simp [names]] at lt
    simpa only [List.idxOf_cons,List.idxOf_append,beq_iff_eq,xi,xj,mi,mj,ite_false,ite_true,Nat.add_lt_add_iff_right] using lt
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp mi
  obtain ⟨u,t,rfl⟩ := List.mem_iff_append.mp m
  rw [show names (u ++ a::t) = names u ++ a.name::names t from List.map_append] at mj ord hd
  have no : a.name ∉ names u :=
    fun m => (List.nodup_append.mp hd).2.2 _ m _ List.mem_cons_self rfl
  have ne : a.name ≠ j := fun e => Nat.lt_irrefl _ (e ▸ ord)
  have jtail : j ∈ names t := by
    rcases List.mem_append.mp mj with h|h
    · rw [List.idxOf_append,List.idxOf_append,ite_eq_right no,ite_eq_left h,
        List.idxOf_cons_self] at ord
      have := List.idxOf_lt_length_of_mem h
      omega
    exact (List.mem_cons.mp h).resolve_left ne.symm
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp jtail
  obtain ⟨v,r,rfl⟩ := List.mem_iff_append.mp mb
  exact ⟨u,a,v,b,r,rfl,rfl,rfl⟩

private theorem opposite {a b : Cell} (v : Valid s)
    (m : a ∈ s.1) (k : b ∈ s.2) (e : a.name = b.name)
    (neg : Select.Neg s a.name) : b.sign = !a.sign := by
  change (signAt s.1 a.name != signAt s.2 a.name) = true at neg
  rw [signAt_mem v.1 m,e,signAt_mem (v.2.nodup v.1) k] at neg
  revert neg
  cases a.sign <;> cases b.sign <;> decide

theorem decompose (v : Proper s) (c : Clear s) (h : Shape s i j) :
    ∃ X : Board, X.state = s ∧ X.B.name = i ∧ X.C.name = j := by
  have full : Near.Cleared s := ⟨v,c,i,j,h⟩
  obtain ⟨A,D,l,r,g,t,eq⟩ := full.aligned
  subst s
  have m := h.one.1
  have n := h.two.1
  obtain ⟨U,b,V,d,W,e,hb,hd⟩ := cut_two v.1.1
    (middle m.1 m.2.1 m.2.2) (middle n.1 n.2.1 n.2.2) h.up
  obtain ⟨R,b',S,d',T,e',hb',hd'⟩ := cut_two (v.1.2.nodup v.1.1)
    (middle (v.1.2.mem_iff.mp m.1) m.2.2 m.2.1)
    (middle (v.1.2.mem_iff.mp n.1) n.2.2 n.2.1) h.down
  subst l r
  have eg := opposite (a := b) (b := b') v.1 (by simp) (by simp)
    (hb.trans hb'.symm) (hb.symm ▸ h.minus)
  have ek := opposite (a := d) (b := d') v.1 (by simp) (by simp)
    (hd.trans hd'.symm) (hd.symm ▸ h.minus')
  refine ⟨⟨A,b,d,⟨D.name,D.sign,g⟩,U,V,W,R,S,T,D.gap,b'.gap,d'.gap,t⟩,?_,hb,hd⟩
  have beq : (⟨b.name,!b.sign,b'.gap⟩ : Cell) = b' := by rw [←eg,hb,←hb']
  have deq : (⟨d.name,!d.sign,d'.gap⟩ : Cell) = d' := by rw [←ek,hd,←hd']
  simp [Board.state,beq,deq]

end Qwe.Rauzy.PaperChord
