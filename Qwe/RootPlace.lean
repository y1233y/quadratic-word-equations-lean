import Qwe.RootCount

/-! Directed gap labels determine both endpoints of each edge. This pins
every variable on its support since the two heads have different names. -/
namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m n p : Place} {s t r : State} {j : Bool}

def Indexed (F : Frame) : Prop := ∀ j, ((F.row j).map (fun a => a.2.2)).Nodup

namespace Indexed

private def readings (b : Bool) (i : Nat) : List Signed.Row :=
  [[(.var (Rauzy.label b i),false)],[(.var (Rauzy.label b i),true)]]

private theorem tagged_labels (m : Place) (z : Point) (b : Bool) (u : Row) :
    (gaps m z (u.map (labelCell b))).map (fun a => a.2.2) =
      (names u).flatMap (readings b) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,List.map_append,ih]
    rfl

private theorem tagged_unique (b : Bool) (u : List Nat) (nd : u.Nodup) :
    (u.flatMap (readings b)).Nodup := by
  induction u with
  | nil => exact .nil
  | cons i u ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have excl (e : Bool) :
        [(.var (Rauzy.label b i),e)] ∉ u.flatMap (readings b) := by
      intro mem
      obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp mem
      simp [readings,Rauzy.label] at h
      exact fresh (show k = i by omega ▸ hk)
    rw [List.flatMap_cons,readings]
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons]
    exact ⟨fun h => h.elim (by simp) (excl false),excl true,ih tail⟩

theorem of_labelled (d : Displays F m r) (l : Labelled r) : Indexed F := by
  obtain ⟨u,v,rfl⟩ := l
  intro b
  apply ((d.row b).map (fun a => a.2.2)).nodup
  have h : side (tagged u) b = (side u b).map (labelCell b) := by cases b <;> rfl
  rw [h,tagged_labels]
  apply tagged_unique
  cases b
  · exact v.1
  · exact v.2.nodup v.1

theorem arc {x y u v : Point} {g : Signed.Row} (idx : Indexed F)
    (ha : (x,y,g) ∈ F.row j) (hb : (u,v,g) ∈ F.row j) : x = u ∧ y = v := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp hb
  have h := idx j
  have e : i = k := by
    apply (h.getElem_inj (hi := by simpa) (hj := by simpa)).mp
    simp [ei,ek]
  subst k
  exact ⟨congrArg Prod.fst (ei.symm.trans ek),
    congrArg (fun a : Arc => a.2.1) (ei.symm.trans ek)⟩

private theorem suffix (idx : Indexed F) {x : Cell} {u : Row}
    (d : gaps m F.root (x::u) ⊆ F.row j) (e : gaps n F.root (x::u) ⊆ F.row j) :
    exit m x = exit n x ∧ ∀ i ∈ names u, ∀ b, m i b = n i b := by
  induction u generalizing x with
  | nil =>
    exact ⟨(idx.arc (d (a := (exit m x,F.root,x.gap)) (by simp [gaps,initial,both]))
      (e (a := (exit n x,F.root,x.gap)) (by simp [gaps,initial,both]))).1,by simp [names]⟩
  | cons y u ih =>
    obtain ⟨hx,hy⟩ := idx.arc
      (d (a := (exit m x,entry m y,x.gap)) (by simp [gaps,initial,both]))
      (e (a := (exit n x,entry n y,x.gap)) (by simp [gaps,initial,both]))
    obtain ⟨hz,rest⟩ := ih (x := y)
      (fun _ h => d (List.mem_append_right _ h))
      (fun _ h => e (List.mem_append_right _ h))
    refine ⟨hx,?_⟩
    intro i hi b
    rcases List.mem_cons.mp hi with rfl | ht
    · unfold entry at hy
      unfold exit at hz
      cases he : y.sign <;> cases b <;> simp [he] at hy hz <;> assumption
    · exact rest _ ht b

theorem unique (idx : Indexed F) (d : Displays F m s) (e : Displays F n s)
    (v : Valid s) (ok : Distinct s) : ∀ i ∈ names s.1, ∀ b, m i b = n i b := by
  have tail (b : Bool) (x : Cell) (u : Row) (eq : side s b = x::u) :
      ∀ i ∈ names u, ∀ c, m i c = n i c := by
    apply (idx.suffix (m := m) (n := n) (j := b) (x := x) (u := u) _ _).2
    · rw [← eq]
      exact (d.row b).subset
    · rw [← eq]
      exact (e.row b).subset
  obtain ⟨x,y,u,w,hx,hy,ne⟩ := Trace.opposed ok false
  intro i hi c
  have hj := v.2.mem_iff.mp hi
  change s.1 = x::u at hx
  change s.2 = y::w at hy
  rw [hx] at hi
  rw [hy] at hj
  rcases List.mem_cons.mp hi with rfl | h
  · exact tail true y w hy _ ((List.mem_cons.mp hj).resolve_left ne) c
  · exact tail false x u hx _ h c

theorem origin (idx : Indexed F) (d : Displays F m s) (e : Displays F n s)
    (v : Valid s) (ok : Distinct s) :
    Trace.origin F m s = Trace.origin F n s := by
  obtain ⟨x,_,u,_,hx,_,_⟩ := Trace.opposed ok false
  change s.1 = x::u at hx
  unfold Trace.origin
  rw [hx,initial,initial]
  exact idx.unique d e v ok x.name (by simp [hx,names]) x.sign

theorem contract_iff (idx : Indexed F) (d : Displays F m s)
    (v : Valid s) (ok : Distinct s) : CanContract F s ↔
      T F (Trace.origin F m s) ≠ B F (Trace.origin F m s) := by
  constructor
  · rintro ⟨n,e,h⟩
    rw [idx.origin d e v ok]
    exact h
  · exact fun h => ⟨m,d,h⟩

end Indexed

theorem placement_linked (h : Start r) (link : Linked r s) (d : Displays F p r) :
    ∃ m, Displays F m s ∧ ∀ n, Displays F n s → ∀ i ∈ names s.1, ∀ b, m i b = n i b := by
  have ok : Proper s :=
    (link.invariant Proper (fun a b _ => propext (iff_of_true a b))) ▸ h.1
  obtain ⟨m,e⟩ := link.fixed d
  exact ⟨m,e,fun _ f => (Indexed.of_labelled d h.2).unique e f ok.1 ok.2.1⟩

end Qwe.Rauzy.Diagram
