import Qwe.PaperChordBoard
/-! The colors on a traversal determine, and are determined by, one
color per connected component of the actual pair of matchings. -/
namespace Qwe.Rauzy.PaperChord
open Diagram Marked
variable {p q : Ink} {a b c c' h e f g : Bool} {n : Nat}
  {D : Chords.Diagram n} {name : Fin n → Nat}

namespace Board
variable (X : Board)

private theorem both (x : Cell) (h : first p x = first q x)
    (g : last p x = last q x) (i : Bool) : p x.name i = q x.name i := by
  rcases (show i = x.sign ∨ i = !x.sign by cases x.sign <;> cases i <;> simp) with rfl|rfl
  · exact h
  · exact g

theorem transport_visits {X : Board} (v : Valid X.state) (r : X.Visits p a b c h e f)
    (eq : ∀ i ∈ X.extra, ∀ j, q i j = p i j) : X.Visits q a b c h e f := by
  have transfer {l : Row} {x y : Bool} (v : PathInk p x l y)
      (sub : names l ⊆ X.extra) : PathInk q x l y := change v fun _ m => eq _ (sub m)
  have low : X.lower.Perm X.extra := (X.partition v).2.2.2.symm
  exact ⟨transfer r.r (fun _ m => low.mem_iff.mp (by simp [lower,m])),
    transfer r.v (fun _ m => by simp [extra,m]),
    transfer r.t (fun _ m => low.mem_iff.mp (by simp [lower,m])),
    transfer r.w (fun _ m => by simp [extra,m]),
    transfer r.s (fun _ m => low.mem_iff.mp (by simp [lower,m])),
    transfer r.u (fun _ m => by simp [extra,m])⟩

theorem determine (v : Valid X.state) (u : Aligned X.state p a) (t : Aligned X.state q a)
    (eq : ∀ i ∈ X.extra, ∀ j, p i j = q i j) :
    ∀ i ∈ names X.state.1, ∀ j, p i j = q i j := by
  obtain ⟨a1,d1,b1,r⟩ := X.row_colors.mp u
  obtain ⟨a2,d2,b2,s⟩ := X.row_colors.mp t
  have g := transport_visits v r (fun i m j => (eq i m j).symm)
  have eb := end_unique g.r s.r
  have ec := end_unique (eb ▸ g.v : PathInk q (last q X.B) X.V (first p X.C)) s.v
  have ah := end_unique (ec ▸ g.t : PathInk q (first q X.C) X.T (first p X.A)) s.t
  have fb := end_unique g.u s.u
  have fc := end_unique (fb ▸ g.s : PathInk q (first q X.B) X.S (last p X.C)) s.s
  intro i mi j
  rcases List.mem_append.mp (X.top_perm.mem_iff.mp mi) with base|m
  · simp only [Board.base,List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl|rfl
    · exact both X.A ah (b1.trans b2.symm) j
    · exact both X.B fb eb j
    · exact both X.C ec fc j
    · exact both X.D (a1.symm.trans (ah.trans a2)) (d1.trans d2.symm) j
  · exact eq i m j

private def endpoints (x : Cell) (a b : Bool) (j : Bool) :=
  if j = x.sign then a else b

theorem recolor (v : Valid X.state) (h : PathInk p a X.word a) :
    ∃ q, Aligned X.state q a ∧ ∀ i ∈ X.extra, ∀ j, q i j = p i j := by
  obtain ⟨b,c,t,e,f,r⟩ := X.traversal.mp h
  obtain ⟨nd,_,disj,_⟩ := X.partition v
  simp only [base,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at nd
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := nd
  let q : Ink := fun i =>
    if i = X.A.name then endpoints X.A t a
    else if i = X.B.name then endpoints X.B f b
    else if i = X.C.name then endpoints X.C c e
    else if i = X.D.name then endpoints X.D t a
    else p i
  have eq (i : Nat) (m : i ∈ X.extra) (j : Bool) : q i j = p i j := by
    have miss : i ∉ X.base := fun h => disj i h m
    simp [base] at miss
    simp [q,miss]
  refine ⟨q,X.row_colors.mpr ?_,eq⟩
  have g := transport_visits v r eq
  simpa [first,last,q,endpoints,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,
    Ne.symm bd,Ne.symm cd] using g

theorem blank_ink {s t : State} (h : blank s = blank t) (p : Ink) (a : Bool) :
    Aligned s p a = Aligned t p a := by
  have same (l : Row) (r : Bool) : PathInk p r (l.map blankCell) a = PathInk p r l a := by
    induction l generalizing r with
    | nil => rfl
    | cons x l ih => simp [PathInk,first,last,blankCell,ih]
  have blanked (u : State) : Aligned (blank u) p a = Aligned u p a := by
    simp [Aligned,blank,same]
  rw [←blanked s,h,blanked]

theorem colors_of_blank {t : State} (v : Proper t) (eq : blank t = blank X.state)
    (chart : Chart D name X.word) :
    Chords.Exactly D.Coloring (2 ^ cycles t) := by
  have valid : Valid X.state := (blank_valid _).mp (by rw [←eq]; exact (blank_valid _).mpr v.1)
  have same : names t.1 = names X.state.1 := by
    simpa [blank,names,blankCell,List.map_map,Function.comp_def] using
      congrArg (fun u => names u.1) eq
  obtain ⟨reg,_,m,d⟩ := frame_ok v.1 v.2.1
  let F := frame t
  let read (f : Labels) := scan (paint F m f) X.word (origin F f)
  have lifted (f : Labels) : Aligned X.state (paint F m f) (origin F f) := by
    rw [←blank_ink eq]
    exact aligned d f
  have loop (f : Labels) := X.loop (lifted f)
  have root (f : Labels) : read f 0 = origin F f := start (loop f)
  refine (Chords.count_bits (classes F) (Seven.classes_nodup F)).transport read ?_ ?_
  · intro f sf g sg ce
    have rt := (root f).symm.trans ((congrFun ce 0).trans (root g))
    apply labels_ext d sf sg rt
    rw [same]
    apply X.determine valid (lifted f) (rt.symm ▸ lifted g)
    have l : Recording (paint F m f) X.word (read f) (origin F f) := recorded (loop f)
    have k : Recording (paint F m g) X.word (read g) (origin F g) := recorded (loop g)
    rw [ce,rt] at l
    exact fun i mi => l.agree k i ((X.word_mem valid _).mpr mi)
  · intro z
    constructor
    · intro h
      obtain ⟨p,r⟩ := chart.restore h
      obtain ⟨q,c,agree⟩ := X.recolor valid r.path
      rw [←blank_ink eq] at c
      obtain ⟨f,sf,rt,copy⟩ := labels_of_aligned d reg v c
      rw [same] at copy
      refine ⟨f,sf,Eq.symm ?_⟩
      apply Recording.eq_scan
      rw [rt]
      refine ⟨?_,r.rest⟩
      intro i x hit
      obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp hit
      have a : x.name ∈ names X.word :=
        List.mem_map_of_mem (by rw [←eq]; exact List.getElem_mem h)
      have b := (X.word_mem valid _).mp a
      have k := X.top_perm.mem_iff.mpr (List.mem_append_right _ b)
      have er (j) : paint F m f x.name j = p x.name j := (copy _ k j).trans (agree _ b j)
      rw [first,last,er,er]
      exact r.read _ _ hit
    · rintro ⟨f,_,rfl⟩
      exact chart.color (recorded (loop f))

theorem colors (v : Proper X.state) (chart : Chart D name X.word) :
    Chords.Exactly D.Coloring (2 ^ cycles X.state) := X.colors_of_blank v rfl chart

theorem rank (v : Proper X.state) (chart : Chart D name X.word)
    (card : n = X.extra.length) :
    ∃ d, Chords.Exactly D.Kernel (2^d) ∧ d ≤ n ∧ cycles X.state = d+1 ∧
      (n-d) + 3 = mu X.state := by
  rw [mu_eq v.1 v.2.1,X.size,←card]
  exact D.rank_formula (X.colors v chart) (base := 4) (by decide)
end Board
end Qwe.Rauzy.PaperChord
