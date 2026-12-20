import Qwe.ChainsRemove

/-! Contract a chosen family of parallel edges, then recover the original
display by replaying the successive two-cell expansions in reverse. -/
namespace Qwe.Rauzy.Chains.Distribution.Kit
open Diagram Merge

inductive Rebuild (M : Kit) : List Nat → State → State → Prop where
  | nil (s : State) : Rebuild M [] s s
  | cons {ids : List Nat} {s t : State} (i : Nat) (d : Bool) (x y : Cell) (h : Signed.Row)
      (prior : Rebuild M ids s t)
      (good : Valid t)
      (hit : y.name ∈ names t.1)
      (up : x.gap = directed M.top (i,d))
      (dn : h = directed M.bottom (i,d)) :
      Rebuild M (i::ids) s ((merged x y h).expand t)

variable (M : Kit) {ids : List Nat} {F : Frame} {m : Place} {s : State}

theorem contract (dis : Displays (M.insert F ids) m s)
    (reg : Regular (M.insert F ids)) (v : Valid s) (ir : Irred s)
    (large : ids.length + 2 ≤ s.1.length)
    (root : F.root ∉ M.points ids) (free : initial m F.root s.1 ∉ M.points ids) :
    ∃ t n, Valid t ∧ Distinct t ∧ Irred t ∧ Displays F n t ∧ Regular F ∧
      initial n F.root t.1 = initial m F.root s.1 ∧
      s.1.length = t.1.length + ids.length ∧ Rebuild M ids t s := by
  induction ids generalizing s m with
  | nil => exact ⟨s,m,v,distinct_of_irred v ir large,ir,dis,reg,rfl,rfl,.nil s⟩
  | cons i ids ih =>
    let a := M.pin i false
    let b := M.pin i true
    let G := M.insert F ids
    change Displays (extend G a b (M.top i) (M.bottom i)) m s at dis
    change Regular (extend G a b (M.top i) (M.bottom i)) at reg
    change F.root ∉ a :: b :: M.points ids at root
    change initial m F.root s.1 ∉ a :: b :: M.points ids at free
    simp only [List.mem_cons,not_or] at root free
    obtain ⟨x,y,u,w,p,q,d,k,eq,dir⟩ := parallel_reads dis reg v
      (a := a) (b := b) (g := M.top i) (j := M.bottom i)
      List.mem_cons_self List.mem_cons_self
      (Ne.symm root.1) (Ne.symm root.2.1) (Ne.symm free.1) (Ne.symm free.2.1)
    subst s
    let t := fold y u w p q d k
    let h := if exit m x = a then M.bottom i else Signed.bar (M.bottom i)
    have size : ids.length + 2 ≤ t.1.length := by
      simp [t,fold] at large ⊢
      omega
    obtain ⟨vt,_,it,eq⟩ := Merge.contract v ir (by simp at large ⊢; omega)
    obtain ⟨dt,init⟩ := removed dis reg v dir
    change initial (fuse m x y) F.root t.1 = initial m F.root (u ++ x::y::w) at init
    obtain ⟨z,n,vz,dz,iz,dn,rz,st,le,hz⟩ := ih dt (Merge.regular reg) vt it size
      root.2.2 (by rw [init]; exact free.2.2)
    refine ⟨z,n,vz,dz,iz,dn,rz,st.trans init,?_,?_⟩
    · simp [fold] at le ⊢
      omega
    · have ne : b ≠ a :=
        (List.nodup_cons.mp (show (a::b::G.top.map Prod.fst).Nodup from reg.top)).1 ∘
          (fun e => List.mem_cons.mpr (.inl e.symm))
      have hit : y.name ∈ names t.1 := by simp [names,t,fold]
      rw [← eq]
      rcases dir with ⟨e,_,j⟩ | ⟨e,_,j⟩
      · exact .cons i false x y h hz vt hit j (by simp [h,e,directed])
      · exact .cons i true x y h hz vt hit j (by simp [h,e,ne,directed])

end Qwe.Rauzy.Chains.Distribution.Kit
