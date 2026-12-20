import Qwe.InvColorPins

/-! A vector in the kernel and a choice of initial bit determine a
color for each alternating cycle. Conversely, any coloring of these
cycles yields a kernel vector. -/
namespace Qwe.Rauzy.Inversion
open Diagram Marked

variable {F : Frame} {m : Place} {s : State} {c : Color} {x : Bits} {a : Bool}

theorem invariant (ht : EqualGaps c F.top) (hb : EqualGaps c F.bottom)
    {p q : Point} (e : Connected F p q) : c p = c q := by
  induction e with
  | self => rfl
  | edge h => exact (List.mem_append.mp h).elim (ht _) (hb _)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem classes_read (d : Displays F m s) (r : Regular F) (v : Proper s)
    (k : Kernel (mat s) (names s.1) x) (a : Bool) :
    ∃ y : (Point → Prop) → Bool, Reads m F.root (fun p => y (Connected F p)) s.1 x a := by
  classical
  obtain ⟨c,h⟩ := paint_exists d r v k a
  have ht : EqualGaps c F.top := fun _ e => h.equal v.1.1 _ (d.top.mem_iff.mpr e)
  have hb : EqualGaps c F.bottom := fun _ e =>
    (h.bottom v.1 k).equal (v.1.2.nodup v.1.1) _ (d.bottom.mem_iff.mpr e)
  let y := fun R : Point → Prop => decide (∃ p, R p ∧ c p = true)
  have eq : (fun p => y (Connected F p)) = c := by
    funext p
    apply Bool.eq_iff_iff.mpr
    change decide (∃ q, Connected F p q ∧ c q = true) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨_,e,one⟩
      exact (invariant ht hb e).trans one
    · exact fun h => ⟨p,.self _,h⟩
  exact ⟨y,by rw [eq]; exact h⟩

private theorem constant (d : Displays F m s) (h : Reads m F.root c s.1 x a)
    (zero : ∀ i ∈ names s.1, x i = false) (q : Point) (hq : q ∈ F.points) : c q = a := by
  rcases point_cases d hq with rfl|⟨i,hi,b,rfl⟩
  · rw [h.stop,Chords.parity_zero zero]
    simp
  · have sum : Chords.parity (names s.1) (fun j => prior (names s.1) i j && x j) = false :=
      Chords.parity_zero (by intro j hj; simp [zero j hj])
    rw [h.pin _ hi b,tone,sum,zero _ hi]
    simp

theorem all_connected (d : Displays F m s) (v : Valid s)
    (full : Full (mat s) (names s.1)) (p : Point) (hp : p ∈ F.points)
    (q : Point) (hq : q ∈ F.points) : Connected F p q := by
  classical
  let c : Color := fun x => decide (Connected F p x)
  have equal {x y : Point} (e : Connected F x y) : c x = c y := by
    have same : Connected F p x ↔ Connected F p y :=
      ⟨fun r => .trans r e,fun r => .trans r (.symm e)⟩
    exact Bool.eq_iff_iff.mpr (by simpa [c] using same)
  have ht : EqualGaps c F.top := by
    rintro ⟨x,y,g⟩ h
    exact equal (.edge (List.mem_append_left _ h))
  have hb : EqualGaps c F.bottom := by
    rintro ⟨x,y,g⟩ h
    exact equal (.edge (List.mem_append_right _ h))
  have zero := full _ (EqualGaps.kernel d v ht hb)
  have t : EqualGaps c (gaps m F.root s.1) := fun _ h => ht _ (d.top.mem_iff.mp h)
  have read := t.read v.1 rfl
  have same := (constant d read zero q hq).trans (constant d read zero p hp).symm
  exact of_decide_eq_true (same.trans (decide_eq_true (.self _)))

private theorem single (p : Point) (hp : p ∈ F.points)
    (h : ∀ q ∈ F.points, Connected F p q) : (classes F).length = 1 := by
  classical
  have eq : F.points.map (Connected F) = F.points.map (fun _ => Connected F p) :=
    List.map_congr_left (fun q hq => ((same_class p q).mpr (h _ hq)).symm)
  rw [classes,eq]
  cases e : F.points with
  | nil => rw [e] at hp; contradiction
  | cons q qs =>
    rw [List.map_cons,List.eraseDups_cons]
    have gone : qs.filter (fun _ => false) = [] := by induction qs <;> simp_all
    simp [List.filter_map,Function.comp_def,gone]

theorem one_cycle (v : Proper s) (full : Full (mat s) (names s.1)) :
    Marked.cycles s = 1 := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  have h : Trace.Good (frame s) m s := ⟨r,d,v.1,v.2.1⟩
  exact single _ h.origin_mem (all_connected d v.1 full _ h.origin_mem)

end Qwe.Rauzy.Inversion
