import Qwe.PaperChordDirection
import Qwe.SevenLong

/-! At a long root the pair joining the first and third points may
be deleted after a local move. The surviving upper neighbor is the
second point and the lower neighbor is unchanged. If both are retained,
the two empty tails of the smaller projection lift to the larger one. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Select Promote
variable {s t u : State} {F G : Frame} {m : Place} {i j : Nat} {a b : Bool}

/-- Each noninitial name is hidden in the projection to the two heads. -/
private theorem pin_other (v : Proper s) (d : Displays F m s) (r : Regular F)
    (o : Other s i) (h : Mem s j) (eq : m i b = m j a) : i = j ∧ b = a := by
  have inside : ∀ k ∈ [X s,Y s], Inside s k := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact ⟨x_mem v,fun z => z.1.2.1 rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨y_mem v,fun z => z.1.2.2 rfl⟩
  obtain ⟨z,p,w,perm,_⟩ := pick (q := [X s,Y s]) v (by simp [xy v])
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) inside
  have hid : Hidden s z i :=
    ⟨o.1,fun h => (show i ∉ [X s,Y s] by simp [o.2.1,o.2.2]) (perm.mem_iff.mp h)⟩
  exact hid.pin_inj v p w d r h eq

private theorem name_of_point (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Emb t s id) (w : Proper t) (e : Displays G m t) (h : Mem s j)
    (atPoint : m j b ∈ G.points) (ne : m j b ≠ G.root) : Mem t j := by
  obtain ⟨k,hk,c,eq⟩ := (point_cases e atPoint).resolve_left ne
  apply Classical.byContradiction
  intro miss
  have o : Other s j := by
    refine ⟨h,fun ex => miss ?_,fun ey => miss ?_⟩
    · rw [ex,p.x]; exact x_mem w
    · rw [ey,p.y]; exact y_mem w
  exact miss ((pin_other v d r o (p.mem hk) eq).1.symm ▸ hk)

private theorem last_two (v : Proper s) (d : Displays F m s) (r : Regular F)
    (o : Other s i) (x : m i b = T F F.root) (y : m i (!b) = T F (second F))
    (long : LongRoot F) :
    ∃ l c z, s.1 = l ++ [c,z] ∧ z.name = i ∧ exit m c = second F := by
  have ne : s.1 ≠ [] := Trace.nonempty v.2.1 false
  obtain ⟨l,z,split⟩ : ∃ l z, s.1 = l ++ [z] :=
    ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  have atEnd : T F F.root = exit m z := exit_root (w := l) d r false split
  have mz : Mem s z.name := by simp [Mem,split,names]
  obtain ⟨eq,sign⟩ := pin_other v d r o mz (x.trans atEnd)
  have en : entry m z = T F (second F) := by
    rw [←y,eq,sign,entry,Bool.not_not]
  have ne' : l ≠ [] := by
    rintro rfl
    apply o.2.1
    rw [X,split,eq]
    rfl
  obtain ⟨a,c,h⟩ : ∃ a c, l = a ++ [c] :=
    ⟨_,_,(List.dropLast_concat_getLast ne').symm⟩
  have whole : s.1 = a ++ [c,z] := by rw [split,h,List.append_assoc]; rfl
  have edge : (entry m z,exit m c,Signed.bar c.gap) ∈ F.top := by
    apply d.top.mem_iff.mp
    rw [whole,gaps_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have prev : T F (entry m z) = exit m c := Splice.partner_of_mem r.top edge
  rw [en] at prev
  have here := (second_point v d r long).1
  have back : T F (T F (second F)) = second F := ((d.gap_perfect r false).closed here).2.2
  exact ⟨a,c,z,whole,eq.symm,prev.symm.trans back⟩

private theorem upper_last (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Emb t s id) (w : Proper t) (e : Displays G m t) (root : G.root = F.root)
    (x : m i b = T F F.root) (y : m i (!b) = T F (second F)) (o : Other s i)
    (ns : names u.1 = (names t.1).filter (fun j => j != i))
    (mx : second F ∈ G.points) (long : LongRoot F) :
    ∃ j, Mem u j ∧ ∃ l, (names s.1).filter (fun j => j != i) = l ++ [j] := by
  obtain ⟨a,c,z,h,hz,hc⟩ := last_two v d r o x y long
  have mem : Mem s c.name := by simp [Mem,names,h]
  have retained : Mem t c.name := name_of_point (b := !c.sign) v d r p w e mem
    (by change exit m c ∈ G.points; rw [hc]; exact mx) (by change exit m c ≠ G.root; rw [hc,root]; exact (second_point v d r long).2.2.1)
  have nd := v.1.1
  rw [h,names,List.map_append] at nd
  have diff : c.name ≠ i := by
    have tail := (List.nodup_append.mp nd).2.1
    simpa [hz] using tail
  refine ⟨c.name,?_,(a.map Cell.name).filter (fun j => j != i),?_⟩
  · rw [Mem,ns]
    exact List.mem_filter.mpr ⟨retained,bne_iff_ne.mpr diff⟩
  · simp [names,h,List.filter_append,diff,hz]

private theorem lower_last (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Emb t s id) (w : Proper t) (e : Displays G m t) (root : G.root = F.root)
    (x : m i b = T F F.root) (y : m i (!b) = T F (second F))
    (ns : names u.1 = (names t.1).filter (fun j => j != i))
    (mq : B F F.root ∈ G.points) (long : LongRoot F) :
    ∃ j, Mem u j ∧ ∃ l, (names s.2).filter (fun j => j != i) = l ++ [j] := by
  have ne : s.2 ≠ [] := Trace.nonempty v.2.1 true
  obtain ⟨a,c,h⟩ : ∃ a c, s.2 = a ++ [c] :=
    ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  have hc : B F F.root = exit m c := exit_root (w := a) d r true h
  have mem : Mem s c.name := v.1.2.mem_iff.mpr (by simp [names,h])
  have orig : F.root ∈ F.points :=
    ((auxiliary_support m F.root (Trace.nonempty v.2.1 false)).trans (d.top.map Prod.fst)).mem_iff.mp
      List.mem_cons_self
  have bot : B F F.root ≠ F.root ∧ B F (B F F.root) = F.root :=
    ((d.gap_perfect r true).closed orig).2
  have retained : Mem t c.name := name_of_point (b := !c.sign) v d r p w e mem
    (by change exit m c ∈ G.points; rw [←hc]; exact mq) (by change exit m c ≠ G.root; rw [←hc,root]; exact bot.1)
  have diff : c.name ≠ i := by
    intro eq
    rw [exit,eq] at hc
    by_cases sign : (!c.sign) = b
    · rw [sign,x] at hc
      apply (second_point v d r long).2.2.1
      rw [←hc]
      exact bot.2
    · have flag : (!c.sign) = !b :=
        (by decide : ∀ u v : Bool, u ≠ v → u = !v) _ _ sign
      rw [flag,y] at hc
      exact long hc.symm
  refine ⟨c.name,?_,(a.map Cell.name).filter (fun j => j != i),?_⟩
  · rw [Mem,ns]
    exact List.mem_filter.mpr ⟨retained,bne_iff_ne.mpr diff⟩
  · simp [names,h,List.filter_append,diff]

private theorem last_max {l f : List Nat} {k : Nat → Bool} {y j : Nat}
    (nd : f.Nodup) (eq : f = l.filter k) (retain : k y = true)
    (last : ∃ a, l.filter k = a ++ [j]) (le : l.idxOf j ≤ l.idxOf y) :
    ∀ z ∈ f, f.idxOf z ≤ f.idxOf y := by
  obtain ⟨a,endAt⟩ := last
  have split := eq.trans endAt
  have kept : k j = true := (List.mem_filter.mp
    (show j ∈ l.filter k by rw [endAt]; simp)).2
  have le' : f.idxOf j ≤ f.idxOf y := by
    rw [eq]
    exact Nat.le_of_not_lt fun lt => (Nat.not_lt.mpr le) ((filter_lt retain kept l).mp lt)
  intro z hz
  apply Nat.le_trans _ le'
  have short := List.idxOf_lt_length_of_mem hz
  rw [split] at short nd ⊢
  have miss : j ∉ a := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rw [List.idxOf_append (a := j),ite_eq_right miss,List.idxOf_cons_self]
  simp only [List.length_append,List.length_cons,List.length_nil] at short
  omega

private theorem delete_last (v : Proper s) (o : Other s i) (a : Emb u s id)
    (vu : Proper u) (cl : Clear u) (twist : PaperChord.Twisted u) (miss : i ∉ names u.1)
    (up : ∃ j, Mem u j ∧ ∃ l, (names s.1).filter (fun j => j != i) = l ++ [j])
    (dn : ∃ j, Mem u j ∧ ∃ l, (names s.2).filter (fun j => j != i) = l ++ [j]) :
    ∃ z, Marked.Projects s z ∧ Proper z ∧ (names s.1).Perm (i :: names z.1) ∧
      Promote.Clear z ∧ PaperChord.Twisted z := by
  let k := fun j : Nat => j != i
  have top : k (X s) = true := bne_iff_ne.mpr o.2.1.symm
  have bot : k (Y s) = true := bne_iff_ne.mpr o.2.2.symm
  have ready {u : Row} (yes : k ((names u).headD 0) = true) (ne : u ≠ []) :
      Plus.Ready k u := by
    cases u with
    | nil => contradiction
    | cons x u => exact ⟨x,u,rfl,yes⟩
  have left := ready (u := s.1) top (Trace.nonempty v.2.1 false)
  have right := ready (u := s.2) bot (Trace.nonempty v.2.1 true)
  obtain ⟨z,D,p⟩ := Projection.project k v.1 v.2.1 left right
  have proj : Marked.Projects s z := ⟨k,D,left,right,p⟩
  have perm : (names s.1).Perm (i :: names z.1) := by
    rw [p.left,←v.1.1.erase_eq_filter]
    exact List.perm_cons_erase o.1
  have same (l : Row) : (names (expandRow D l)).headD 0 = (names l).headD 0 := by
    cases l <;> rfl
  have xz : X z = X s := by rw [←p.exactRows]; exact (same z.1).symm
  have yz : Y z = Y s := by rw [←p.exactRows]; exact (same z.2).symm
  have clear : Promote.Clear z := by
    unfold Promote.Clear
    rw [xz,yz]
    constructor
    · obtain ⟨j,hj,h⟩ := up
      have le : U s j ≤ U s (Y s) := by
        rw [a.y]
        exact Nat.le_of_not_lt fun lt =>
          (Nat.not_lt.mpr (cl.1 j hj)) ((a.u (y_mem vu) hj).mp lt)
      exact last_max p.valid.1 p.left bot h le
    · obtain ⟨j,hj,h⟩ := dn
      have le : V s j ≤ V s (X s) := by
        rw [a.x]
        exact Nat.le_of_not_lt fun lt =>
          (Nat.not_lt.mpr (cl.2 j hj)) ((a.v (x_mem vu) hj).mp lt)
      have endAt := last_max (p.valid.2.nodup p.valid.1) p.right top h le
      exact fun j hj => endAt _ (p.valid.2.mem_iff.mp hj)
  have vz : Proper z := ⟨p.valid,p.distinct,clear_irred p.valid p.distinct clear⟩
  have sub : names u.1 ⊆ names z.1 := by
    intro j hj
    exact (List.mem_cons.mp (perm.mem_iff.mp (a.mem hj))).resolve_left
      (fun e => miss (e ▸ hj))
  exact ⟨z,proj,vz,perm,clear,twist.embed vu (a.factor (proj.embedding v vz) sub)⟩

theorem root_clear (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Emb t s id) (w : Proper t) (e : Displays G m t) (_rg : Regular G)
    (root : G.root = F.root) (x : m i b = T F F.root) (y : m i (!b) = T F (second F))
    (o : Select.Other t i) (pu : Marked.Projects t u) (vu : Proper u)
    (ns : names u.1 = (names t.1).filter (fun j => j != i))
    (cl : Promote.Clear u) (twist : PaperChord.Twisted u)
    (mx : second F ∈ G.points) (mq : B F F.root ∈ G.points) (long : LongRoot F) :
    ∃ z, Marked.Projects s z ∧ Proper z ∧ (names s.1).Perm (i :: names z.1) ∧
      Promote.Clear z ∧ PaperChord.Twisted z := by
  have big : Other s i := p.other o
  have a : Emb u s id := (pu.embedding w vu).trans p
  have miss : i ∉ names u.1 := by simp [ns]
  exact delete_last v big a vu cl twist miss
    (upper_last v d r p w e root x y big ns mx long)
    (lower_last v d r p w e root x y ns mq long)

end Qwe.Rauzy.Seven
