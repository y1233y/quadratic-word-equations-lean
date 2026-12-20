import Qwe.GapTransfer
import Qwe.RauzyCore

/-! Split a checkpoint into its internal permutations and literal gaps.
    The order test certifies that there are no internal names in a gap. -/
namespace Qwe.Signed

namespace Cross

open Rauzy (pack names)

variable {e f : Eqn} {s : Rauzy.State}

private theorem splitWord (e : Eqn) (u : Row) :
    ∃ (d : Row) (v : Rauzy.Row), u = d ++ pack v ∧ order e u = names v := by
  induction u with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons a u ih =>
    obtain ⟨d,v,eq,ord⟩ := ih
    rcases a with ⟨j | j,b⟩
    · by_cases h : internal e j = true
      · refine ⟨[],⟨j,b,d⟩ :: v,by simp [eq],?_⟩
        simp only [order,List.filterMap_cons,selected,ite_eq_left h]
        exact congrArg (j :: ·) ord
      · refine ⟨(.var j,b)::d,v,by simp [eq],?_⟩
        simp only [order,List.filterMap_cons,selected,ite_eq_right h]
        exact ord
    · exact ⟨(.con j,b)::d,v,by simp [eq],ord⟩

theorem atHead (e : Eqn) (x : Nat) (b : Bool) (u : Row) (inside : internal e x = true) :
    ∃ (c : Rauzy.Cell) (v : Rauzy.Row), c.name = x ∧
      (.var x,b)::u = pack (c::v) ∧ order e ((.var x,b)::u) = names (c::v) := by
  obtain ⟨d,v,eq,ord⟩ := splitWord e u
  refine ⟨⟨x,b,d⟩,v,rfl,by simp [eq],?_⟩
  simp only [order,List.filterMap_cons,selected,ite_eq_left inside]
  exact congrArg (x :: ·) ord

theorem pack_pos {i : Nat} {u : Rauzy.Row} (hi : i ∈ names u) :
    0 < count i (pack u) := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    rw [Rauzy.pack_cons,count_cons,count_append]
    rcases List.mem_cons.mp hi with eq | hm
    · have e : i = c.name := eq
      simp [bit,e]; omega
    · have pos := ih hm
      omega

theorem complete (e : Eqn) (u : Rauzy.Row) (inside : ∀ x ∈ names u, internal e x = true) :
    u.length ≤ (order e (pack u)).length ∧
    ((order e (pack u)).length = u.length →
      order e (pack u) = names u ∧ ∀ a ∈ u, order e a.gap = []) := by
  induction u with
  | nil => exact ⟨Nat.le_refl _,fun _ => ⟨rfl,by simp⟩⟩
  | cons c u ih =>
    have here := inside c.name List.mem_cons_self
    obtain ⟨le,done⟩ := ih (fun i h => inside _ (List.mem_cons_of_mem _ h))
    have eq : order e (pack (c::u)) = c.name :: (order e c.gap ++ order e (pack u)) := by
      rw [← order_append,Rauzy.pack_cons]
      simp [order,selected,here]
    rw [eq,List.length_cons,List.length_cons,List.length_append]
    refine ⟨by omega,fun h => ?_⟩
    have gap : order e c.gap = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨ord,gs⟩ := done (by omega)
    refine ⟨by rw [gap,ord]; rfl,?_⟩
    intro a ma
    rcases List.mem_cons.mp ma with rfl | m
    · exact gap
    · exact gs _ m

theorem active (s : Rauzy.State) (valid : Rauzy.Valid s) (i : Nat) (m : i ∈ names s.1) :
    internal (pack s.1,pack s.2) i = true :=
  decide_eq_true ⟨pack_pos m,pack_pos (valid.2.mem_iff.mp m)⟩

theorem distinct (s : Rauzy.State) (ok : Ready (pack s.1,pack s.2)) :
    Rauzy.Distinct s := by
  obtain ⟨a,b,c,d,u,v,h,ne,_,_⟩ := ok
  rcases s with ⟨_ | ⟨x,l⟩,_ | ⟨y,r⟩⟩ <;> simp at h
  exact ⟨x.name,y.name,names l,names r,rfl,rfl,by rw [h.1.1.1,h.2.1.1]; exact ne⟩

theorem mirrorRep (src : Rep e s) : Rep e.swap s.swap := by
  have valid : Rauzy.Valid s.swap := ⟨src.valid.2.nodup src.valid.1, src.valid.2.symm⟩
  obtain ⟨i,j,u,v,l,r,ne⟩ := src.distinct
  exact ⟨valid,⟨j,i,v,u,r,l,Ne.symm ne⟩,congrArg Prod.swap src.unpack,
    by simpa using src.right,by simpa using src.left⟩

theorem chunkOrder (h : Chunk e f) :
    (order e e.1).Perm (order f f.1) ∧ (order e e.2).Perm (order f f.2) := by
  have one {a b : Eqn} (m : Transfer a b) :
      (order a a.1).Perm (order b b.1) ∧ (order a a.2).Perm (order b b.2) := by
    constructor <;> apply List.perm_iff_count.mpr <;> intro x <;>
      simp only [count_order,m.internal_eq,(m.count_eq x).1,(m.count_eq x).2]
  induction h with
  | one m => exact one m
  | cons m _ _ ih => exact ⟨(one m).1.trans ih.1,(one m).2.trans ih.2⟩

end Cross

theorem Ready.rep {e : Eqn} {sys : Sys} (h : Ready e) (bal : Balanced (e::sys)) :
    ∃ s, Rep e s := by
  obtain ⟨x,y,b,d,u,v,rfl,ne,hx,hy⟩ := h
  let a : Eqn := ((.var x,b)::u,(.var y,d)::v)
  have ax : internal a x = true := decide_eq_true ⟨by simp [a,bit]; omega,hx⟩
  have ay : internal a y = true := decide_eq_true ⟨hy,by simp [a,bit]; omega⟩
  obtain ⟨c,l,xc,pl,ol⟩ := Cross.atHead a x b u ax
  obtain ⟨z,r,yz,pr,oright⟩ := Cross.atHead a y d v ay
  have nd := bal.order_nodup
  have perm := bal.order_perm
  change (order a ((.var x,b)::u)).Nodup at nd
  change (order a ((.var x,b)::u)).Perm (order a ((.var y,d)::v)) at perm
  rw [ol] at nd perm
  rw [oright] at perm
  refine ⟨(c::l,z::r),⟨nd,perm⟩,
    ⟨c.name,z.name,Rauzy.names l,Rauzy.names r,rfl,rfl,by rw [xc,yz]; exact ne⟩,?_,ol,oright⟩
  simp only [Rauzy.unpack,List.append_nil]
  exact Prod.ext pl.symm pr.symm

end Qwe.Signed
