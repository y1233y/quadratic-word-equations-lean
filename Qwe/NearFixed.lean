import Qwe.PaperInverse
import Qwe.PaperCoreRank
import Qwe.NearAnchor
import Qwe.NearFrameRank
import Qwe.NearUniform

/-! One common list for a fixed rooted diagram, without a condition
that the states are already linked by a sequence of moves. -/
namespace Qwe.Rauzy.Marked
open Diagram Near Select Promote
variable {a b : Nat} {le : a ≤ b} {outer : Frame}

private theorem points {s : State} {m : Place} (d : Displays outer m s) :
    outer.points.length = 2*s.1.length :=
  by simpa [Frame.points] using d.top.length_eq.symm.trans (gaps_length ..)

def Preparation (le : a ≤ b) (K : Nat) (P : State → Prop) : Prop :=
  ∀ {s : State}, Proper s → 6 ≤ mu s → (geometry a b le).X s →
    ¬(geometry a b le).Yplus s → ∃ t i j, Context t i j ∧ P t ∧
    Cost (K * s.1.length) s t ∧ Cost (K * s.1.length) t s

theorem usual_preparation (budget : fiveCost + 12 + prepCost a ≤ b) :
    Preparation le (prepCost a) (fun _ => True) := by
  intro s v hi x y
  obtain ⟨t,i,j,_,ctx,f,g⟩ := prepare budget hi (show Region s s from ⟨v,rfl,.refl _⟩) x y
  exact ⟨t,i,j,ctx,trivial,f,g⟩

def OrderRule (le : a ≤ b) (K : Nat) (P : State → Prop) : Prop := ∀ {s t : State} {i j : Nat} {f l n},
    Context t l n → P t → Emb s t f → Proper s → Clear s → Shape s i j → Reduced s →
    6 ≤ mu s → (a + 1 + K ≤ b → ¬(geometry a b le).Y s) → Clique s i j

def FramePool : Prop := ∀ {F : Frame}, Regular F → Indexed F →
    ∃ pool : List State, pool.length = 3 * F.points.length ∧
      ∀ z s, Displayed F z (canonWord F z) s →
        ∃ w ∈ pool, Proper w ∧ blank w = normal z (canonWord F z) ∧
          Cost (fare F) s w ∧ Cost (fare F) w s

/-- Lemma 20 on a fixed frame with distinct directed gap labels.
The common pool is chosen before the state or its placement. -/
theorem lemma20_frame_using {K : Nat} {P : State → Prop} (le : a ≤ b) (order : OrderRule le K P)
    (choose : FramePool) (prep : Preparation le K P)
    (r : Regular outer) (labels : Indexed outer)
    (hi : 6 ≤ outer.points.length / 2 - (classes outer).length) :
    ∃ pool : List State, pool.length ≤ 6 * (outer.points.length / 2) ∧
      ∀ s, Proper s → ∀ m, Displays outer m s →
        (geometry a b le).X s → ¬(geometry a b le).Yplus s →
        ∃ q ∈ pool, Cost ((K + 357) * s.1.length) s q ∧
          Cost ((K + 357) * s.1.length) q s := by
  by_cases hit : ∃ root, Proper root ∧ ∃ m, Displays outer m root
  case neg => exact ⟨[],Nat.zero_le _,fun s p m ds => False.elim (hit ⟨s,p,m,ds⟩)⟩
  obtain ⟨root,vr,m,d⟩ := hit
  obtain ⟨base⟩ := uniform vr r d
  let F := Cuts.core outer
  have idx := core_indexed labels d r
  rw [points d, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  obtain ⟨pool,size,hit⟩ := choose (F := F) base.regular idx
  let out := pool.map (fun t => Cuts.expand base.M t (onA base.L))
  have num : out.length = pool.length := List.length_map _
  have vertices : F.points.length ≤ 2 * root.1.length := by
    have h := List.length_filter_le (freePoint outer) outer.points
    simpa only [F,Cuts.core,Frame.points,List.length_map] using Nat.le_trans h (Nat.le_of_eq (points d))
  refine ⟨out,by rw [num,size]; omega,?_⟩
  intro s prop m ds x y
  have hs : 6 ≤ mu s := by rw [frame_rank prop ds r]; exact hi
  have len0 : s.1.length = root.1.length := by
    have e := (points ds).symm.trans (points d)
    omega
  obtain ⟨v,i,j,ctx,pt,toV,fromV⟩ := prep prop hs x y
  have rv := (toV.displays prop.1).mp ⟨m,ds⟩
  rw [len0] at toV fromV
  obtain ⟨u,i',j',A,vu,clear,sh,r,emb,showing,fit,out',back'⟩ := base.get rv ctx
  have high : 6 ≤ mu u := by
    obtain ⟨n,du⟩ := showing
    have eq := frame_rank prop (base.arranged ds) base.inserted
    rw [Inverse.insert_rank du base.inserted,←frame_rank vu du base.regular] at eq
    exact eq ▸ hs
  have exclude : a + 1 + K ≤ b → ¬(geometry a b le).Y u := by
    intro cap
    apply Inverse.excluded le cap vu fit base.M prop _ y
    rw [len0]
    exact back'.trans fromV
  obtain ⟨t,z,n,vt,form,_,size',p,q⟩ :=
    collection vu clear sh (order ctx pt emb vu clear sh r high exclude)
  obtain ⟨m,d⟩ := (p.displays vu.1).mp showing
  have len : n = wordSize F z := size'.symm.trans (word_size form d)
  obtain ⟨w,mem,vw,shape,go,back⟩ := hit z t ⟨vt,by rw [form,len]; rfl,m,d⟩
  obtain ⟨X,hx,f⟩ := expand_to base.M vu.1 (p.trans go) fit
  obtain ⟨Y,hy,g⟩ := expand_from base.M vw.1 (back.trans q) fit
  have hz := fit_A vw shape base.nd
  have found : Cuts.expand base.M w (onA base.L) ∈ out := List.mem_map_of_mem mem
  have first := ((toV.trans out').trans f).trans (adjust base.M vw shape (canonical_sign _) hx hz)
  have last := ((adjust base.M vw shape (canonical_sign _) hz hy).trans g).trans (back'.trans fromV)
  have cap := base.le
  have one := positive vr
  have travel : fare F ≤ 72 * root.1.length := by unfold fare; omega
  rw [len0]
  exact ⟨_,found,first.mono (by rw [Nat.add_mul]; omega),
    last.mono (by rw [Nat.add_mul]; omega)⟩

theorem lemma20_frame (le : a ≤ b) (budget : fiveCost + 12 + prepCost a ≤ b)
    (r : Regular outer) (labels : Indexed outer)
    (hi : 6 ≤ outer.points.length / 2 - (classes outer).length) :
    ∃ pool : List State, pool.length ≤ 6 * (outer.points.length / 2) ∧
      ∀ s, Proper s → ∀ m, Displays outer m s →
        (geometry a b le).X s → ¬(geometry a b le).Yplus s →
        ∃ q ∈ pool, Cost ((prepCost a + 357) * s.1.length) s q ∧
          Cost ((prepCost a + 357) * s.1.length) q s :=
  lemma20_frame_using le (fun c _ e v cl sh r _ _ => clique_of_embedding c e v cl sh r)
    (fun r i => anchor_pool r i) (usual_preparation budget) r labels hi

end Qwe.Rauzy.Marked
