import Qwe.PaperFiveProjection

/-! Definition 31, without a fixed list of source rows.
Only the five-name projection in the second test is required
to be irreducible. All prescribed gap contents are transported
backwards from the given endpoint. -/
namespace Qwe.Rauzy.Near
open Marked Promote Finite Select Inversion
variable {p w : Local.Row} {s t z : State} {k : Nat → Bool}

def Retains (z s : State) : Prop :=
  ∃ keep, Plus.Ready keep s.1 ∧ Plus.Ready keep s.2 ∧ Bare z (restrictTo keep s)

private theorem ready_blank (u : Row) :
    Plus.Ready k (u.map blankCell) ↔ Plus.Ready k u := by
  cases u <;> simp [Plus.Ready,blankCell]

private theorem retains_blank (s : State) : Retains z (blank s) ↔ Retains z s := by
  simp only [Retains,Bare,blank_restrictTo]
  have eq : blank (blank s) = blank s := by
    simp [blank,blankCell,List.map_map,Function.comp_def]
  rw [eq]
  exact exists_congr fun _ =>
    and_congr (ready_blank _) (and_congr (ready_blank _) Iff.rfl)

private theorem retains_rename (h : Retains z s) (e : Equivalent s t) : Retains z t := by
  obtain ⟨k,top,bot,p⟩ := h
  obtain ⟨f,d,hf,sf,rfl⟩ := e
  let g i := Classical.choose (sf i)
  let r := k ∘ g
  have left (i : Nat) : g (f i) = i := hf _ _ (Classical.choose_spec (sf (f i)))
  have adapt (u : Row) (a : Plus.Ready k u) : Plus.Ready r (u.map (paint f d)) := by
    obtain ⟨x,w,rfl,h⟩ := a
    exact ⟨_,_,rfl,by simp [r,paint,left,h]⟩
  have row (u : Row) :
      (u.map (paint f d)).filter (fun x => r x.name) =
        (u.filter (fun x => k x.name)).map (paint f d) := by
    rw [List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun x _ => congrArg k (left x.name))
  have eq : Equivalent (restrictTo k s) (restrictTo r (rename f d s)) :=
    ⟨f,d,hf,sf,Prod.ext (row s.1).symm (row s.2).symm⟩
  exact ⟨r,adapt _ top,adapt _ bot,Equivalent.trans p eq.bare⟩

theorem Retains.bare (h : Retains z s) (e : Bare s t) : Retains z t :=
  (retains_blank t).mp (retains_rename ((retains_blank s).mpr h) e)

theorem Retains.expand {d : Expansion} (h : Retains z s) (v : Valid s)
    (big : Valid (expandState d s)) : Retains z (expandState d s) := by
  obtain ⟨k,ht,hb,q⟩ := h
  let old := fun i => decide (i ∈ names s.1)
  let selected := fun i => k i && old i
  have ready (u : Row) (sub : names u ⊆ names s.1) (rd : Plus.Ready k u) :
      Plus.Ready selected (expandRow d u) := by
    obtain ⟨x,w,rfl,hx⟩ := rd
    have mem : x.name ∈ names s.1 := sub List.mem_cons_self
    exact ⟨_,_,rfl,by simp [selected,old,hx,mem]⟩
  refine ⟨selected,ready _ (List.Subset.refl _) ht,ready _ v.2.symm.subset hb,?_⟩
  unfold Bare at q ⊢
  rw [← restrictTo_comp k old,blank_restrictTo,show blank (restrictTo old (expandState d s)) =
    blank s from blank_retain d v big,← blank_restrictTo]
  exact q

private theorem erase_row (l : List Nat) (p : Local.Row)
    (eq : l = (Local.indices p.length).filter l.contains) :
    restrictTo l.contains (state p) =
      pair (l.map Int.ofNat) (p.filter fun x => l.contains x.natAbs) := by
  apply Prod.ext
  · change ((Local.top p.length).map cell).filter _ = (l.map Int.ofNat).map cell
    rw [List.filter_map,Local.top,List.filter_map]
    apply congrArg (List.map cell)
    apply congrArg (List.map Int.ofNat)
    exact eq.symm
  · exact List.filter_map

private theorem kept_valid (v : Valid (state p)) (k : Nat → Bool) :
    Valid (restrictTo k (state p)) := by
  have eq (u : Row) : names (u.filter (fun x => k x.name)) = (names u).filter k :=
    List.filter_map.symm
  simp only [Valid,restrictTo,eq]
  exact ⟨List.Pairwise.filter k v.1,v.2.filter k⟩

theorem selected {l : List Nat} (v : Valid (state p)) (pos : 0 < p.length)
    (h : Local.project p l = some w) : Retains (state w) (state p) := by
  unfold Local.project at h
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨eq,head⟩,last⟩ := ok
  have nz : ∀ x ∈ l.map Int.ofNat, x ≠ 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have mem := (List.mem_filter.mp (eq ▸ hi : i ∈ (Local.indices p.length).filter l.contains)).1
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    simp; omega
  have pv := kept_valid v l.contains
  rw [erase_row _ _ eq] at pv
  have e := norm pv nz
  rw [Option.some.inj h,←erase_row _ _ eq] at e
  refine ⟨l.contains,?_,?_,e.symm.bare⟩
  · cases p with
    | nil => contradiction
    | cons x xs =>
      simp only [state,pair,Local.top,Local.indices,List.length_cons,List.range_succ_eq_map,
        List.map_cons]
      exact ⟨_,_,rfl,head⟩
  · cases p with
    | nil => contradiction
    | cons x xs => exact ⟨_,_,rfl,last⟩


def HasFive (s : State) :=
  ∃ z, Proper z ∧ (z.1.length = 5 ∧ Base z ∧ cycles z = 1) ∧ Retains z s

theorem HasFive.projection (h : HasFive s) (v : Proper s) :
    ∃ u, Projects s u ∧ Proper u ∧ u.1.length = 5 ∧ Base u ∧ cycles u = 1 := by
  obtain ⟨z,vz,⟨n,b,one⟩,keep,top,bot,eq⟩ := h
  obtain ⟨u,d,m⟩ := Projection.project keep v.1 v.2.1 top bot
  have e : Bare z u := by rw [Bare,←m.blank_restrict]; exact eq
  have vu := e.proper vz
  obtain ⟨f,num⟩ := Numbering.of_bare vz.1 e
  exact ⟨u,⟨keep,d,top,bot,m⟩,vu,by simpa [names,n] using congrArg List.length num.top,
    (Emb.numbered num vz).base vz b,(Seven.bare_cycles vz vu e).symm.trans one⟩

/-- No restriction on reducibility of the normalized pair w
containing the five-name target. -/
def IncomingFive (p : Local.Row) :=
  ∃ w z, Local.valid w = true ∧ Local.ShortPath w p ∧
    Proper z ∧ (z.1.length = 5 ∧ Base z ∧ cycles z = 1) ∧ Retains z (state w)

theorem through_five (v : Proper s) (pr : Projects s t)
    (h : Bare (state p) t) (hit : IncomingFive p) :
    ∃ r, Proper r ∧ HasFive r ∧ Cost 12 r s := by
  obtain ⟨w,z,q,⟨_,cap,steps⟩,vz,act,ret⟩ := hit
  have vw := valid_of_local q
  obtain ⟨_,_,p',len,e⟩ := realize steps vw (Equivalent.refl _)
  obtain ⟨_,d,_,_,m⟩ := pr
  obtain ⟨r,cs,path,eq,le⟩ := Incoming.replay p' (Equivalent.trans (Equivalent.symm e) h)
  have ok := Incoming.valid_before d path (by rw [m.exactRows]; exact v.1)
  obtain ⟨bs,out,ns,_⟩ := path.lift d ok
  rw [m.exactRows] at out
  have vr : Proper (expandState d r) :=
    ⟨ok,Incoming.distinct d (eq.distinct (Finite.distinct q)),out.irred ok v.2.2⟩
  have kept := (ret.bare eq).expand (eq.valid vw) ok
  exact ⟨_,vr,⟨_,vz,act,kept⟩,(Cost.of_path out).mono (by
    rw [ns]
    exact Nat.le_trans (runs_le_length _) (by omega))⟩

end Qwe.Rauzy.Near
