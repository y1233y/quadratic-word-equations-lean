import Qwe.PaperMarkerChain

/-! A single family of labels and marker indices for all displays
of a given frame. No path or connectedness hypothesis on the two
displayed states is used. -/
namespace Qwe.Rauzy.Near
open Diagram Marked Chains.Distribution Select Promote Markers

structure Uniform (F : Frame) (count : Nat) where
  M : Kit
  L : List Nat
  nd : L.Nodup
  le : L.length ≤ count
  regular : Regular (Cuts.core F)
  inserted : Regular (M.insert (Cuts.core F) L)
  arranged : ∀ {s n}, Displays F n s → Displays (M.insert (Cuts.core F) L) n s
  get : ∀ {s i j}, (∃ m, Displays F m s) → Context s i j →
    ∃ t i' j' A, Proper t ∧ Clear t ∧ Shape t i' j' ∧ Reduced t ∧
      Emb t s id ∧ (∃ m, Displays (Cuts.core F) m t) ∧
      Fits t L A ∧ Cost 1 s (Cuts.expand M t A) ∧ Cost 1 (Cuts.expand M t A) s

variable {F : Frame} {m : Place} {root : State}

/-- The arrangement of the first display changes only the order of
the arc lists. The same arrangement works for every other display. -/
theorem arrange_all (r : Regular F) (d : Displays F m root) :
    ∃ M : Kit, ∃ L : List Nat, L.Nodup ∧ L.length ≤ root.1.length ∧
      Regular (M.insert (Cuts.core F) L) ∧
      ∀ {s n}, Displays F n s → Displays (M.insert (Cuts.core F) L) n s := by
  obtain ⟨M,L,nd,e,reg,len,_⟩ := Cuts.arrange d r
  let G := M.insert (Cuts.core F) L
  have same : G.root = F.root := rfl
  have top : F.top.Perm G.top := by
    have p : (gaps m G.root root.1).Perm G.top := e.top
    rw [same] at p
    exact d.top.symm.trans p
  have bottom : F.bottom.Perm G.bottom := by
    have p : (gaps m G.root root.2).Perm G.bottom := e.bottom
    rw [same] at p
    exact d.bottom.symm.trans p
  exact ⟨M,L,nd,by omega,reg,fun h => ⟨h.meet,h.top.trans top,h.bottom.trans bottom⟩⟩

/-- First part of Lemma 37. The enumeration of markers is fixed by
the frame. Only the order of forming the initial positive chain can
depend on the state. The rotation and its completion cost one run
in each direction. -/
theorem lemma37_reduce {s : State} {M : Kit} {L : List Nat}
    (c : Cleared s) (ds : Displays (M.insert (Cuts.core F) L) m s)
    (reg : Regular (M.insert (Cuts.core F) L)) (nd : L.Nodup) :
    ∃ t i' j' A, Proper t ∧ Clear t ∧ Shape t i' j' ∧ Reduced t ∧
      Emb t s id ∧ (∃ m, Displays (Cuts.core F) m t) ∧
      Fits t L A ∧ Cost 1 s (Cuts.expand M t A) ∧ Cost 1 (Cuts.expand M t A) s := by
  have ok := core_regular reg
  obtain ⟨J,t,u,w,pJ,ct,em,dt,rot,rb⟩ := head_chain c ds reg
  obtain ⟨a,b,p⟩ := ct.base
  have red := reduced_of_nonparallel dt ok ct.ok (core_np ok) p.first p.second
  obtain ⟨go,back,good⟩ := rot.both c
  obtain ⟨A,matchA,dom,eq⟩ := rb.canonical ct.ok.1 good.1 (pJ.nodup nd)
  have perm : (ids (names t.1) A).Perm L := matchA.trans pJ.symm
  exact ⟨t,a,b,A,ct.ok,ct.cl,p,red,em,⟨u,dt⟩,⟨⟨dom,perm.symm.nodup nd⟩,perm⟩,
    go.equiv (Equivalent.refl _) eq.symm,back.equiv eq.symm (Equivalent.refl _)⟩

theorem uniform (_v : Proper root) (r : Regular F) (d : Displays F m root) :
    Nonempty (Uniform F root.1.length) := by
  obtain ⟨M,L,nd,le,reg,showing⟩ := arrange_all r d
  have ok := core_regular reg
  refine ⟨M,L,nd,le,ok,reg,showing,?_⟩
  rintro s i j ⟨n,ds⟩ context
  have c : Cleared s := ⟨context.ok,context.cl,i,j,context.sh⟩
  exact lemma37_reduce c (showing ds) reg nd

theorem basis (v : Start root) (_hi : 6 ≤ mu root) : Nonempty (Basis root) := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1.1 v.1.2.1
  obtain ⟨b⟩ := uniform v.1 r d
  exact ⟨b.M,b.L,b.nd,b.le,b.regular,fun reg c => b.get (reg.2.2.fixed d) c⟩

end Qwe.Rauzy.Near
