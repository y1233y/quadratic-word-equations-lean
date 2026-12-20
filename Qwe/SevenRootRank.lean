import Qwe.SevenNoBypass
import Qwe.SevenLong
import Qwe.SevenCount

/-! Deleting the first and third points of the root cycle preserves
the number of cycles and shortens that cycle by two points. Collapse the two removed points onto
the second point. In each matching one of the removed points was
its partner, so each old edge maps into a single new cycle. -/
namespace Qwe.Rauzy.Seven
open Diagram Marked

variable {F G : Frame} {s u : State} {m : Place} {i : Nat} {b : Bool}
    {x y z a : Point}

private def collapse (G : Frame) (z a : Point) : Point := if a ∈ G.points then a else z

private theorem class_bound (sub : G.points ⊆ F.points)
    (edge : ∀ a b g, (a,b,g) ∈ F.top ++ F.bottom →
      Connected G (collapse G z a) (collapse G z b)) :
    (classes G).length ≤ (classes F).length := by
  classical
  have carry {a b : Point} (h : Connected F a b) :
      Connected G (collapse G z a) (collapse G z b) := by
    induction h with
    | self => exact .self _
    | edge m => exact edge _ _ _ m
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
  let rep (c : Point → Prop) :=
    if h : ∃ t ∈ G.points, Connected F t = c then Classical.choose h else z
  have onto : classes G ⊆ (classes F).map (fun c => Connected G (rep c)) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    refine List.mem_map.mpr ⟨Connected F a,classes_mem _ (sub ha),?_⟩
    have witness : ∃ t ∈ G.points, Connected F t = Connected F a := ⟨a,ha,rfl⟩
    have eq := Classical.choose_spec witness
    have con := carry ((same_class _ _).mp eq.2)
    simp only [collapse,ite_eq_left ha,ite_eq_left eq.1] at con
    simp only [rep,dite_eq_left witness]
    exact (same_class _ _).mpr con
  simpa only [List.length_map] using (classes_nodup G).length_le_of_subset onto

private theorem neighbor (reg : Regular G) (j : Bool) (h : a ∈ G.points) :
    Connected G a (partner (endpoints (G.row j)) a) := by
  obtain ⟨⟨a,b,g⟩,mem,rfl⟩ := List.mem_map.mp ((reg.row_support j).mem_iff.mpr h)
  rw [Splice.partner_of_mem (reg.row_nodup _) mem]
  cases j
  · exact .edge (List.mem_append_left _ mem)
  · exact .edge (List.mem_append_right _ mem)

/-- If the old partner of a retained point is absent, the new
partner also had an absent partner. Those two absent points differ. -/
private theorem cross {L M : Point → Point}
    (sub : G.points ⊆ F.points)
    (outside : ∀ t ∈ F.points, t ∉ G.points → t = x ∨ t = y)
    (big : ∀ t ∈ F.points, L t ∈ F.points ∧ L t ≠ t ∧ L (L t) = t)
    (small : ∀ t ∈ G.points, M t ∈ G.points ∧ M t ≠ t ∧ M (M t) = t)
    (keep : ∀ t ∈ G.points, L t ∈ G.points → M t = L t)
    (adj : ∀ t ∈ G.points, Connected G t (M t))
    (touch : L y = z) (ha : a ∈ G.points) (out : L a ∉ G.points) :
    Connected G a z := by
  obtain ⟨ma,ne,mm⟩ := small a ha
  have first := big a (sub ha)
  have other := big (M a) (sub ma)
  have miss : L (M a) ∉ G.points := by
    intro hit
    have eq : L (M a) = a := (keep _ ma hit).symm.trans mm
    exact out ((congrArg L eq).symm.trans other.2.2 ▸ ma)
  have diff : L (M a) ≠ L a := fun eq =>
    ne (other.2.2.symm.trans ((congrArg L eq).trans first.2.2))
  have hit : L a = y ∨ L (M a) = y := by
    rcases outside _ first.1 out with h|h
    · exact .inr ((outside _ other.1 miss).resolve_left (fun e => diff (e.trans h.symm)))
    · exact .inl h
  rcases hit with h|h
  · rw [←touch,←h,first.2.2]
    exact .self _
  · rw [←touch,←h,other.2.2]
    exact adj _ ha

private theorem mapped_row {j : Bool} {a b : Point} {g : Signed.Row}
    (reg : Regular F) (d : Displays F m s) (rg : Regular G) (e : Displays G m u)
    (sub : G.points ⊆ F.points)
    (outside : ∀ t ∈ F.points, t ∉ G.points → t = x ∨ t = y)
    (keep : ∀ t ∈ G.points, partner (endpoints (F.row j)) t ∈ G.points →
      partner (endpoints (G.row j)) t = partner (endpoints (F.row j)) t)
    (touch : partner (endpoints (F.row j)) y = z) (arc : (a,b,g) ∈ F.row j) :
    Connected G (collapse G z a) (collapse G z b) := by
  let L := partner (endpoints (F.row j))
  let M := partner (endpoints (G.row j))
  have big (t : Point) (h : t ∈ F.points) := (d.gap_perfect reg j).closed h
  have small (t : Point) (h : t ∈ G.points) := (e.gap_perfect rg j).closed h
  have jump {t : Point} (h : t ∈ G.points) (gone : L t ∉ G.points) : Connected G t z :=
    cross sub outside big small keep (fun _ m => neighbor rg j m) touch h gone
  have ab : L a = b := Splice.partner_of_mem (reg.row_nodup j) arc
  have ba : L b = a := Splice.partner_of_mem (reg.row_nodup j) (d.reverse arc)
  unfold collapse
  split <;> split
  · rename_i ha hb
    have eq : M a = b := (keep a ha (by change L a ∈ G.points; rw [ab]; exact hb)).trans ab
    rw [←eq]
    exact neighbor rg j ha
  · rename_i ha hb
    exact jump ha (by rw [ab]; exact hb)
  · rename_i ha hb
    exact .symm (jump hb (by rw [ba]; exact ha))
  · exact .self _

private theorem missing (d : Displays F m s) (w : Proper u)
    (e : Displays G m u) (rg : Regular G) (root : G.root = F.root)
    (perm : (names s.1).Perm (i :: names u.1)) (ex : m i b = x) (ey : m i (!b) = y) :
    ∀ t ∈ F.points, t ∉ G.points → t = x ∨ t = y := by
  intro a ha miss
  rcases Inversion.point_cases d ha with rfl|⟨j,hj,c,rfl⟩
  · have good : Trace.Good G m u := ⟨rg,e,w.1,w.2.1⟩
    rw [←root] at miss
    exact False.elim (miss ((good.aux false).support.mem_iff.mp List.mem_cons_self))
  rcases List.mem_cons.mp (perm.mem_iff.mp hj) with rfl|kept
  · by_cases eq : c = b
    · exact .inl (eq ▸ ex)
    · have other : c = !b := by cases c <;> cases b <;> first | rfl | contradiction
      exact .inr (other ▸ ey)
  · exact False.elim (miss (Inversion.pin_points e rg w _ kept c))

private theorem ret_trace (g : Regular G) (j : Bool) {x y : Point} {w : Signed.Row}
    (edge : (x,y,w) ∈ G.row j) (v : Proper s) (d : Displays F m s)
    (pr : Projects s u) (vu : Proper u) (e : Displays G m u) (root : G.root = F.root) :
    Joined F m (Hidden s u) x y := by
  have mx : x ∈ G.points := (g.row_support j).mem_iff.mp (List.mem_map_of_mem edge)
  have eq : partner (endpoints (G.row j)) x = y := Splice.partner_of_mem (g.row_nodup j) edge
  obtain ⟨g,_,inside,_,hid⟩ := projected_segment v d pr vu e g root (t := u)
    (fun _ m => m) j mx eq
  apply joined_forward (g := g) _ hid
  have sub : F.row j ⊆ F.top ++ F.bottom := by
    cases j
    · exact fun _ h => List.mem_append_left _ h
    · exact fun _ h => List.mem_append_right _ h
  exact List.Subset.trans inside sub

/-- If all deleted pairs are internal to their original cycles, no
two original cycles can become connected by a projected edge. -/
private theorem stays (g : Regular G) (v : Proper s) (d : Displays F m s)
    (pr : Projects s u) (vu : Proper u) (e : Displays G m u) (root : G.root = F.root)
    (inside : ∀ i, Hidden s u i → Connected F (m i false) (m i true))
    {x y : Point} (path : Connected G x y) : Connected F x y := by
  have carry {a b : Point} (h : Joined F m (Hidden s u) a b) : Connected F a b := by
    induction h with
    | cycle h => exact h
    | pair h => exact inside _ h
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  induction path with
  | self => exact .self _
  | edge h =>
    rcases List.mem_append.mp h with a|a
    · exact carry (ret_trace g false a v d pr vu e root)
    · exact carry (ret_trace g true a v d pr vu e root)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem no_lost_cycle (root : F.root ∈ G.points)
    (outside : ∀ t ∈ F.points, t ∉ G.points → Connected F F.root t)
    (back : ∀ {x y}, Connected G x y → Connected F x y) :
    (classes F).length ≤ (classes G).length := by
  classical
  let rep (c : Point → Prop) :=
    if h : ∃ t ∈ G.points, Connected G t = c then Classical.choose h else F.root
  have kept (a : Point) (m : a ∈ G.points) :
      Connected F a ∈ (classes G).map (fun c => Connected F (rep c)) := by
    refine List.mem_map.mpr ⟨Connected G a,classes_mem _ m,?_⟩
    have witness : ∃ t ∈ G.points, Connected G t = Connected G a := ⟨a,m,rfl⟩
    have eq := (Classical.choose_spec witness).2
    simp only [rep,dite_eq_left witness]
    exact (same_class _ _).mpr (back ((same_class _ _).mp eq))
  have sub : classes F ⊆ (classes G).map (fun c => Connected F (rep c)) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    by_cases m : a ∈ G.points
    · exact kept a m
    · rw [← (same_class _ _).mpr (outside a ha m)]
      exact kept _ root
  simpa only [List.length_map] using (classes_nodup F).length_le_of_subset sub

open scoped Classical in
noncomputable def rootPoints (F : Frame) :=
  F.points.countP (fun x => decide (Connected F F.root x))

private theorem root_shrink (reg : Regular F) (rg : Regular G)
    (sub : G.points ⊆ F.points)
    (outside : ∀ t ∈ F.points, t ∉ G.points → Connected F F.root t)
    (same : ∀ x ∈ G.points, Connected F F.root x ↔ Connected G G.root x)
    (len : F.points.length = G.points.length + 2) :
    rootPoints F = rootPoints G + 2 := by
  classical
  let p (x : Point) := decide (x ∈ G.points)
  have perm : (F.points.filter p).Perm G.points := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter p reg.top) rg.top).mpr
    intro x
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  let other := F.points.filter fun x => !p x
  have split : (G.points ++ other).Perm F.points :=
    (perm.symm.append_right other).trans (List.filter_append_perm p _)
  have two : other.length = 2 := by
    have k := split.length_eq
    rw [List.length_append] at k
    omega
  have lost : other.countP (fun x => decide (Connected F F.root x)) = 2 := by
    rw [←two]
    apply List.countP_eq_length.mpr
    intro x m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact decide_eq_true (outside x a (by simpa [p] using b))
  unfold rootPoints
  rw [← split.countP_eq,List.countP_append,lost]
  exact congrArg (· + 2) (List.countP_congr fun x m => by simpa using same x m)

/-- §9.3. On the actual reduced diagram the root cycle loses two points,
the cycle count is unchanged, and n, the half-length and μ each drop by one. -/
theorem root_deletion (reg : Regular F) (d : Displays F m s) (v : Proper s) (long : LongRoot F)
    (pr : Projects s u) (w : Proper u) (perm : (names s.1).Perm (i :: names u.1))
    (x : m i b = T F F.root) (y : m i (!b) = T F (second F))
    (high : 6 < mu s) : ∃ G, Regular G ∧ Displays G m u ∧ G.root = F.root ∧
      (classes G).length = (classes F).length ∧ rootPoints F = rootPoints G + 2 ∧
      rootPoints F / 2 = rootPoints G / 2 + 1 ∧ s.1.length = u.1.length + 1 ∧
      mu s = mu u + 1 := by
  have proj := pr
  obtain ⟨_,_,_,_,model⟩ := pr
  obtain ⟨G,rg,e,root,sub⟩ := model.display d reg
  have gap := missing d w e rg root perm x y
  have touch : T F (T F (second F)) = second F :=
    ((d.gap_perfect reg false).closed (second_point v d reg long).1).2.2
  have old : ∀ a b g, (a,b,g) ∈ F.top ++ F.bottom →
      Connected G (collapse G (second F) a) (collapse G (second F) b) := by
    intro a b g mem
    rcases List.mem_append.mp mem with top|bot
    · exact mapped_row (j := false) reg d rg e sub gap
        (fun _ h k => (model.survive d reg e rg root h k).1 rfl) touch top
    · exact mapped_row (j := true) reg d rg e sub (fun a h k => (gap a h k).symm)
        (fun _ h k => (model.survive d reg e rg root h k).2 rfl) rfl bot
  have here : F.root ∈ G.points := by
    have good : Trace.Good G m u := ⟨rg,e,w.1,w.2.1⟩
    rw [←root]
    exact (good.aux false).support.mem_iff.mp List.mem_cons_self
  have one : Connected F F.root (T F F.root) := neighbor reg false (sub here)
  have three : Connected F F.root (T F (second F)) :=
    (second_point v d reg long).2.1.trans (neighbor reg false (second_point v d reg long).1)
  have outside : ∀ t ∈ F.points, t ∉ G.points → Connected F F.root t := by
    intro t mt no
    rcases gap _ mt no with rfl|rfl
    · exact one
    · exact three
  have back : ∀ {a c}, Connected G a c → Connected F a c := by
    apply stays rg v d proj w e root
    intro j hj
    have ji := (List.mem_cons.mp (perm.mem_iff.mp hj.1)).resolve_right hj.2
    subst j
    have touch : Connected F (m i b) (m i (!b)) := by
      rw [x,y]
      exact one.symm.trans three
    cases b
    · exact touch
    · exact touch.symm
  have eq := Nat.le_antisymm (class_bound sub old) (no_lost_cycle here outside back)
  have size : s.1.length = u.1.length + 1 := by simpa [names] using perm.length_eq
  have length : F.points.length = G.points.length + 2 := by
    have l : F.points.length = 2*s.1.length := by
      simpa [Frame.points] using (d.top.length_eq.symm.trans (gaps_length ..))
    have r : G.points.length = 2*u.1.length := by
      simpa [Frame.points] using (e.top.length_eq.symm.trans (gaps_length ..))
    omega
  have change := root_shrink reg rg sub outside (by
    intro a ha
    rw [root]
    refine ⟨fun conn => ?_,fun conn => back conn⟩
    have carry {a c} (h : Connected F a c) :
        Connected G (collapse G (second F) a) (collapse G (second F) c) := by
      induction h with
      | self => exact .self _
      | edge m => exact old _ _ _ m
      | symm _ ih => exact .symm ih
      | trans _ _ ih jh => exact .trans ih jh
    simpa only [collapse,ite_eq_left here,ite_eq_left ha] using carry conn) length
  refine ⟨G,rg,e,root,eq,change,by omega,size,?_⟩
  rw [Marked.mu_eq v.1 v.2.1,count_classes v d reg] at high ⊢
  rw [Marked.mu_eq w.1 w.2.1,count_classes w e rg,eq]
  omega

theorem root_rank (reg : Regular F) (d : Displays F m s) (v : Proper s) (long : LongRoot F)
    (pr : Projects s u) (w : Proper u) (perm : (names s.1).Perm (i :: names u.1))
    (x : m i b = T F F.root) (y : m i (!b) = T F (second F))
    (high : 6 < mu s) : 6 ≤ mu u := by
  obtain ⟨_,_,_,_,_,_,_,_,drop⟩ := root_deletion reg d v long pr w perm x y high
  omega

end Qwe.Rauzy.Seven
