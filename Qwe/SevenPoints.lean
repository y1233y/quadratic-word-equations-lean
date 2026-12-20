import Qwe.SevenComplete
import Qwe.RootPlace

/-! Lemma 19(2) on prescribed points. Each matching edge has two
directed readings. Distinct readings within each matching determine
the final placement on every used pin, with the very same signed
renaming that identifies the terminal rows. -/
namespace Qwe.Rauzy.Seven
open Diagram

/-- Transport and the path of moves use the same sequence. The endpoint
renaming fixes every directed gap. Changing the reference sign of i
interchanges its two pins. All intermediate states are proper. -/
def PointPath (F : Frame) (s : State) (m : Place) (t : State) (n : Place) : Prop :=
  ∃ as u o f δ, Path s as u ∧ Transport F s m as u o ∧ Displays F o u ∧
    rename f δ u = t ∧ (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
    (∀ i ∈ names u.1, ∀ b, n (f i) (b != δ i) = o i b) ∧
    (∀ w bs cs, Path s bs w → Path w cs u → Proper w) ∧
    runs as ≤ runConstant * s.1.length ∧ as.length ≤ runConstant * s.1.length ^ 2

variable {F : Frame} {s t root : State} {m n p : Place} {l r : Parity.Tag}

private theorem on_points {as : List Act} {u : State}
    (idx : Indexed F) (d : Displays F m s) (e : Displays F n t)
    (v : Proper s) (w : Proper t) (path : Path s as u) (eq : Equivalent u t)
    (runs_le : runs as ≤ runConstant * s.1.length)
    (length_le : as.length ≤ runConstant * s.1.length ^ 2) : PointPath F s m t n := by
  obtain ⟨o,di,tr⟩ := path_formula d v.1 path
  have proper := eq.symm.proper w
  obtain ⟨f,δ,hf,sf,rfl⟩ := eq
  obtain ⟨n',da,pin⟩ := Align.display di f δ hf sf
  refine ⟨as,u,o,f,δ,path,tr,di,rfl,hf,sf,?_,?_,runs_le,length_le⟩
  · intro i hi b
    have mem : f i ∈ names (rename f δ u).1 := by
      simp only [rename,names_paint]
      exact List.mem_map_of_mem hi
    rw [idx.unique e da w.1 w.2.1 (f i) mem,pin]
    simp
  · intro z bs cs left right
    have vz := left.valid v.1
    exact ⟨vz,left.distinct v.2.1,right.irred vz proper.2.2⟩

/-- Both paths stay on F. The equality of parities is sufficient
without any prior reachability assumption on the two states. -/
theorem bounds_on_points (reg : Regular F) (idx : Indexed F)
    (d : Displays F m s) (e : Displays F n t) (v : Proper s) (w : Proper t)
    (sl : Parity.Stable l) (sr : Parity.Stable r) (ns : Parity.Unique l r s)
    (a : Marked.seven s) (b : Marked.seven t) :
    Parity.I l r s = Parity.I l r t ↔ PointPath F s m t n ∧ PointPath F t n s m := by
  have c := Shared.pair ⟨F,m,n,reg,d,e⟩ v w sl sr ns
  constructor
  · intro same
    obtain ⟨_,_,_,_,go,eq,back,eq',u,u',z,z'⟩ := (bounds c a b).mp same
    rw [c.same_size] at u' z'
    exact ⟨on_points idx d e v w go eq u z,on_points idx e d w v back eq' u' z'⟩
  · rintro ⟨⟨as,u,_,f,δ,go,_,_,eq,hf,sf,_,_,le,_⟩,_⟩
    have cost : Cost (runConstant * s.1.length) s t :=
      ⟨as,u,go,⟨f,δ,hf,sf,eq⟩,le⟩
    exact cost.interleaved v.1 sl sr ns

/-- With the paper's distinct initial labels, the label and orientation
conditions follow from a single initial display on this frame. -/
theorem labelled_points (reg : Regular F) (rootDisplay : Displays F p root)
    (start : Start root) (d : Displays F m s) (e : Displays F n t)
    (v : Proper s) (w : Proper t) (a : Marked.seven s) (b : Marked.seven t) :
    parity s = parity t ↔ PointPath F s m t n ∧ PointPath F t n s m := by
  have h : Shared root s := ⟨F,p,m,reg,rootDisplay,d⟩
  exact bounds_on_points reg (Indexed.of_labelled rootDisplay start.2) d e v w
    index_stable index_stable (h.unique index_stable index_stable start.unique) a b

end Qwe.Rauzy.Seven
