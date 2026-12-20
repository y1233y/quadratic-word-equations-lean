import Qwe.PaperChordLegColors

/-! Count the actual components of any two matchings whose expanded
edge paths are recorded by the tour. The order of the arcs within a
matching and the words labelling them are immaterial. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked Inversion

structure Presents (F : Frame) (m : Place) (l : Tour) : Prop where
  top : (endpoints F.top).Perm (endpoints (tops m F.root l))
  bottom : (endpoints F.bottom).Perm (endpoints (bottoms m l))

theorem presents (x : Point) (m : Place) (l : Tour) :
    Presents (diagram m x l) m l := ⟨.refl _,.refl _⟩

variable {F : Frame} {m : Place} {x : Point} {l : Tour} {n : Nat}
  {D : Chords.Diagram n} {name : Fin n → Nat} {c : Color}

theorem presents_points (r : Presents F m l) (h : Closed m F.root l) :
    F.points.Perm (marks l ++ pins m (up l)) := by
  have a : F.points.Perm (diagram m F.root l).points := by
    simpa [endpoints,List.map_map,Function.comp_def,Frame.points,diagram] using
      r.top.map Prod.fst
  exact a.trans h.points

theorem equal_gaps {u v : List Arc} (p : (endpoints u).Perm (endpoints v)) :
    EqualGaps c u ↔ EqualGaps c v := by
  have iff (w) : EqualGaps c w ↔ ∀ e ∈ endpoints w, c e.1 = c e.2 := by
    simp [EqualGaps,endpoints]; grind
  simp only [iff,p.mem_iff]

def shade (F : Frame) (f : Labels) : Color := fun x => f (Connected F x)

private theorem follow (r : Presents F m l) (h : Closed m F.root l) (f : Labels) :
    Routes (paint F m f) (shade F f) (origin F f) l (origin F f) := by
  have gap {x y : Point} (g : Connected F x y) : shade F f x = shade F f y :=
    congrArg f ((same_class x y).mpr g)
  have a : EqualGaps (shade F f) F.top :=
    fun _ w => gap (.edge (List.mem_append_left _ w))
  have b : EqualGaps (shade F f) F.bottom :=
    fun _ w => gap (.edge (List.mem_append_right _ w))
  have g := routes.mp ⟨(equal_gaps r.top).mp a,(equal_gaps r.bottom).mp b⟩
  rw [h.cycle] at g
  exact g

private theorem labeled (r : Presents F m l) (h : Closed m F.root l)
    {p : Ink} {a : Bool} (path : PathInk p a (word l) a) :
    ∃ f, Chords.Supported (classes F) f ∧ origin F f = a ∧
      ∀ i ∈ up l, ∀ j, paint F m f i j = p i j := by
  classical
  obtain ⟨c,top,bot,rt,agree⟩ := h.extend path
  have ht : EqualGaps c F.top := (equal_gaps r.top).mpr top
  have hb : EqualGaps c F.bottom := (equal_gaps r.bottom).mpr bot
  let f : Labels := fun C => decide (C ∈ classes F ∧ ∃ y, C y ∧ c y = true)
  have read (y : Point) (hy : y ∈ F.points) : f (Connected F y) = c y := by
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq,classes_mem _ hy,true_and]
    exact ⟨fun ⟨_,e,t⟩ => (invariant ht hb e).trans t,fun t => ⟨y,.self _,t⟩⟩
  have root : F.root ∈ marks l := by
    have last (x : Point) (l : Tour) (ne : l ≠ []) : finish x l ∈ marks l := by
      induction l generalizing x with
      | nil => contradiction
      | cons g l ih =>
        cases l with
        | nil => simp [finish,marks]
        | cons =>
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih g.stop (by simp)))
    simpa only [h.cycle] using last F.root l h.nonempty
  have points := presents_points r h
  refine ⟨f,fun C no => by simp [f,no],(read _ (points.mem_iff.mpr (List.mem_append_left _ root))).trans rt,?_⟩
  exact fun i hi j => (read _ (points.mem_iff.mpr (List.mem_append_right _
    (pin_mem.mpr ⟨i,hi,j,rfl⟩)))).trans (agree i hi j)

theorem colors (r : Presents F m l) (h : Closed m F.root l) (chart : Chart D name (word l)) :
    Chords.Exactly D.Coloring (2^(classes F).length) := by
  classical
  let read (f : Labels) := scan (paint F m f) (word l) (origin F f)
  have recd (f : Labels) : Recording (paint F m f) (word l) (read f) (origin F f) :=
    recorded (follow r h f).path
  have root (f : Labels) : read f 0 = origin F f := start (follow r h f).path
  refine (Chords.count_bits (classes F) (Seven.classes_nodup F)).transport read ?_ ?_
  · intro f sf g sg eq
    have rt := (root f).symm.trans ((congrFun eq 0).trans (root g))
    have k := recd f
    rw [eq,rt] at k
    have pe := k.agree (recd g)
    have a := follow r h f
    rw [rt] at a
    have me := (a.transfer (d := shade F f) (q := paint F m g) (by simp)
      (fun i hi j => (pe i hi j).symm)).determine (follow r h g)
    funext C
    by_cases hit : C ∈ classes F
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hit)
      rcases List.mem_append.mp ((presents_points r h).mem_iff.mp hy) with m|b
      · exact me _ m
      obtain ⟨i,hi,j,rfl⟩ := pin_mem.mp b
      exact pe i (h.mem.mpr hi) j
    rw [sf C hit,sg C hit]
  · intro z
    constructor
    · intro ok
      obtain ⟨p,rec⟩ := chart.restore ok
      obtain ⟨f,sf,rt,agree⟩ := labeled r h rec.path
      refine ⟨f,sf,Eq.symm ?_⟩
      apply Recording.eq_scan
      rw [rt]
      refine ⟨?_,rec.rest⟩
      intro i t hit
      have mt := h.mem.mp (at_name hit |> List.mem_of_getElem?)
      rw [first,last,agree _ mt,agree _ mt]
      exact rec.read _ _ hit
    · rintro ⟨f,_,rfl⟩
      exact chart.color (recd f)

end Qwe.Rauzy.PaperChord.Tour
