import Qwe.PaperChordGeneral
import Qwe.EightFrame

/-! Obtain the compact tour from abstract matchings, without a pair of
rows realizing the contracted frame. The first-repeat argument here
follows SevenCoordinates, allowing even the two-point root cycle. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked
variable {F : Frame} {n : Nat}

structure Matchings (F : Frame) : Prop where
  root : F.root ∈ F.points
  top : Perfect F.points (endpoints F.top)
  bottom : Perfect F.points (endpoints F.bottom)

theorem Matchings.reg (r : Matchings F) : Regular F := by
  have eq (l : List Arc) : (endpoints l).map Prod.fst = l.map Prod.fst := by
    simp [endpoints,Function.comp_def]
  exact ⟨r.top.support.nodup r.top.nd,eq _ ▸ r.bottom.nd,by
    rw [←eq,←eq F.bottom]; exact r.top.support.trans r.bottom.support.symm⟩

private def step (F : Frame) (i : Nat) :=
  if i % 2 = 0 then Diagram.T F else Diagram.B F

private def visit (F : Frame) : Nat → Point
  | 0 => F.root
  | i+1 => step F i (visit F i)

private theorem Matchings.next (r : Matchings F) (i : Nat) {x : Point} (h : x ∈ F.points) :
    step F i x ∈ F.points ∧ step F i x ≠ x ∧ step F i (step F i x) = x := by
  unfold step
  split
  · exact r.top.closed h
  · exact r.bottom.closed h

private theorem Matchings.mem (r : Matchings F) (i : Nat) : visit F i ∈ F.points := by
  induction i with
  | zero => exact r.root
  | succ i ih => exact (r.next i ih).1

private theorem Matchings.back (r : Matchings F) (i : Nat) :
    step F i (visit F (i+1)) = visit F i :=
  (r.next i (r.mem i)).2.2

private def Simple (F : Frame) (n : Nat) :=
  ∀ i j, i < j → j < n → visit F i ≠ visit F j

private theorem Simple.nodup (h : Simple F n) : ((List.range n).map (visit F)).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
  exact h i j lt (by simpa using hj)

private theorem first_hit (r : Matchings F) :
    ∃ n i, i < n ∧ visit F n = visit F i ∧ Simple F n := by
  let P := fun n => ∃ i < n, visit F n = visit F i
  have collision : ∃ n, P n := by
    apply Classical.byContradiction
    intro none
    have fresh : Simple F (F.points.length + 1) :=
      fun i j lt _ eq => none ⟨j,i,lt,eq.symm⟩
    have le := fresh.nodup.length_le_of_subset (l₂ := F.points) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact r.mem i)
    simp at le
    omega
  obtain ⟨k,hk⟩ := collision
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prev : ∃ j < k, P j
    · obtain ⟨j,lt,hj⟩ := prev
      exact ih j lt hj
    obtain ⟨i,lt,e⟩ := hk
    exact ⟨k,i,lt,e,fun a b ab bk eq => prev ⟨b,bk,a,ab,eq.symm⟩⟩

private structure Round (F : Frame) (n : Nat) : Prop where
  pos : 0 < n
  simple : Simple F (2*n)
  close : visit F (2*n) = visit F 0

private theorem first_return (r : Matchings F) : ∃ n, Round F n := by
  obtain ⟨_|k,i,lt,e,nd⟩ := first_hit r
  · contradiction
  have ne : i % 2 ≠ k % 2 := by
    intro same
    have back := r.back k
    rw [e] at back
    have f : visit F (i+1) = visit F k := by
      rw [visit,show step F i = step F k by simp only [step,same]]
      exact back
    by_cases eq : i = k
    · subst i
      exact (r.next k (r.mem k)).2.1 e
    exact nd (i+1) k (by omega) (by omega) f
  cases i with
  | zero =>
    have len : k+1 = 2*((k+1)/2) := by omega
    exact ⟨(k+1)/2,by omega,by rw [←len]; exact nd,by rw [←len]; exact e⟩
  | succ i =>
    have back := r.back k
    rw [e,show step F k = step F i by
      have eq : k % 2 = i % 2 := by omega
      simp only [step,eq],r.back] at back
    exact False.elim (nd i k (by omega) (by omega) back)

private theorem Round.top (r : Matchings F) (_c : Round F n) (i : Nat) (lt : i < 2*n) :
    Diagram.T F (visit F i) = visit F (EightPairs.T i) := by
  unfold EightPairs.T
  split
  · next even => rw [visit,step,ite_eq_left even]
  · next odd =>
      cases i with
      | zero => contradiction
      | succ i =>
        have even : i % 2 = 0 := by omega
        simpa only [step,ite_eq_left even,Nat.add_sub_cancel] using r.back i

private theorem Round.bottom (r : Matchings F) (c : Round F n) (i : Nat) (lt : i < 2*n) :
    Diagram.B F (visit F i) = visit F (EightPairs.lower n n i) := by
  unfold EightPairs.lower
  split
  · next even =>
      split
      · next zero =>
        subst i
        have pos := c.pos
        have back := r.back (2*n-1)
        have odd : (2*n-1) % 2 ≠ 0 := by omega
        rw [show 2*n-1+1 = 2*n by omega,c.close,step,ite_eq_right odd] at back
        exact back
      · next nonzero =>
        rw [ite_eq_right (Nat.ne_of_lt lt)]
        cases i with
        | zero => contradiction
        | succ i =>
          have odd : i % 2 ≠ 0 := by omega
          simpa only [step,ite_eq_right odd,Nat.add_sub_cancel] using r.back i
  · next odd =>
    have forward : Diagram.B F (visit F i) = visit F (i+1) := by
      rw [visit,step,ite_eq_right odd]
    split
    · next last => rw [forward,last,c.close]
    · next notLast => rw [ite_eq_right (show i ≠ 2*n-1 from by omega),forward]

private def Seen (F : Frame) (n : Nat) (x : Point) := ∃ i < 2*n, visit F i = x

private theorem follow (r : Matchings F) (c : Round F n) {x y : Point}
    (e : (x,y) ∈ endpoints F.top ++ endpoints F.bottom) (h : Seen F n x) : Seen F n y := by
  obtain ⟨i,lt,rfl⟩ := h
  rcases List.mem_append.mp e with a|a
  · refine ⟨EightPairs.T i,by unfold EightPairs.T; split <;> omega,?_⟩
    exact (c.top r i lt).symm.trans (r.top.get a)
  · refine ⟨EightPairs.lower n n i,?_,?_⟩
    · unfold EightPairs.lower
      split <;> split <;> first | omega | split <;> omega
    · exact (c.bottom r i lt).symm.trans (r.bottom.get a)

private theorem seen_iff (r : Matchings F) (c : Round F n)
    {x y : Point} (conn : Connected F x y) : Seen F n x ↔ Seen F n y := by
  induction conn with
  | self => rfl
  | edge h =>
    rcases List.mem_append.mp h with a|a
    · have e := List.mem_map_of_mem (f := fun e : Arc => (e.1,e.2.1)) a
      exact ⟨follow r c (List.mem_append_left _ e),
        follow r c (List.mem_append_left _ (r.top.paired e).2)⟩
    · have e := List.mem_map_of_mem (f := fun e : Arc => (e.1,e.2.1)) a
      exact ⟨follow r c (List.mem_append_right _ e),
        follow r c (List.mem_append_right _ (r.bottom.paired e).2)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem covers (r : Matchings F) (c : Round F n) (one : (classes F).length = 1) :
    ((List.range (2*n)).map (visit F)).Perm F.points := by
  apply (List.perm_ext_iff_of_nodup c.simple.nodup r.reg.top).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact r.mem i
  · intro hx
    obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp one
    have unique (p) (h : p ∈ F.points) : Connected F p = u :=
      List.mem_singleton.mp (eq ▸ classes_mem p h)
    have conn := (same_class _ _).mp ((unique _ r.root).trans (unique x hx).symm)
    have pos := c.pos
    obtain ⟨i,hi,e⟩ := (seen_iff r c conn).mp ⟨0,by omega,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩

private theorem both_here {x : Point} {ps : List Point} {es : List Pair}
    (h : Perfect ps es) (mem : x ∈ ps) : mates x (partner es x) ⊆ es := by
  obtain ⟨⟨a,b⟩,e,rfl⟩ := List.mem_map.mp (h.support.mem_iff.mpr mem)
  change mates a (partner es a) ⊆ es
  rw [h.get e]
  intro p hp
  rcases List.mem_cons.mp hp with e'|e'
  · exact e' ▸ e
  · exact List.mem_singleton.mp e' ▸ (h.paired e).2

private theorem walk (m : Place) (r : Matchings F) (i : Nat) (e : i % 2 = 0) (n : Nat) :
    ∃ l : Tour, l.length = n ∧ visit F i :: marks l =
      (List.range' i (2*n+1)).map (visit F) ∧
      finish (visit F i) l = visit F (i+2*n) ∧ up l = [] ∧ down l = [] ∧
      endpoints (tops m (visit F i) l) ⊆ endpoints F.top ∧
      endpoints (bottoms m l) ⊆ endpoints F.bottom := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,rfl,by simp [finish],rfl,rfl,by simp [tops,endpoints],by simp [bottoms,endpoints]⟩
  | succ n ih =>
    obtain ⟨l,len,ms,f,u,d,p,q⟩ := ih (i+2) (by omega)
    refine ⟨⟨[],visit F (i+1),[],visit F (i+2)⟩ :: l,by simp [len],?_,?_,u,d,?_,?_⟩
    · rw [marks,show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
        List.range'_succ,List.range'_succ,List.map_cons,List.map_cons,ms]
    · rw [finish,f,show i+2+2*n = i+2*(n+1) by omega]
    · rw [tops,endpoints,List.map_append]
      refine List.append_subset.mpr ⟨?_,p⟩
      change mates (visit F i) (visit F (i+1)) ⊆ endpoints F.top
      rw [visit,step,ite_eq_left e]
      exact both_here r.top (r.mem _)
    · rw [bottoms,endpoints,List.map_append]
      refine List.append_subset.mpr ⟨?_,q⟩
      change mates (visit F (i+1)) (visit F (i+2)) ⊆ endpoints F.bottom
      rw [show visit F (i+2) = Diagram.B F (visit F (i+1)) by
        rw [visit,step,ite_eq_right (show (i+1)%2 ≠ 0 by omega)]]
      exact both_here r.bottom (r.mem _)

private theorem endpoint_perm {u : List Arc} {es : List Pair} {ps : List Point}
    (h : Perfect ps es) (sub : endpoints u ⊆ es) (src : (u.map Prod.fst).Perm ps) :
    es.Perm (endpoints u) := by
  let f := fun x => (x,partner es x)
  have eq (l : List Pair) (s : l ⊆ es) : (l.map Prod.fst).map f = l := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id l)
    rintro ⟨x,y⟩ mem
    exact Prod.ext rfl (h.get (s mem))
  have st : ((endpoints u).map Prod.fst).Perm ps := by
    simpa [endpoints,Function.comp_def] using src
  have p := (h.support.trans st.symm).map f
  rw [eq _ (fun _ h => h),eq _ sub] at p
  exact p

theorem compact_tour (m : Place) (r : Matchings F) (one : (classes F).length = 1) :
    ∃ l : Tour, Closed m F.root l ∧ Presents F m l ∧ up l = [] ∧ (marks l).Perm F.points := by
  obtain ⟨n,c⟩ := first_return r
  obtain ⟨l,len,ms,f,u,d,p,q⟩ := walk m r 0 rfl n
  rw [←List.range_eq_range', List.range_succ, List.map_append,List.map_singleton,c.close] at ms
  have ord : (marks l).Perm F.points :=
    (List.Perm.cons_inv (a := visit F 0) (by rw [ms]; exact List.perm_append_comm)).trans
      (covers r c one)
  have closed : Closed m F.root l := by
    rw [Nat.zero_add,c.close] at f
    exact ⟨List.length_pos_iff.mp (len.symm ▸ c.pos),f,by rw [u,d],
      by simp [u,pins,ord.symm.nodup r.reg.top]⟩
  have src := closed.points.trans (by simpa [u,pins] using ord : (marks l ++ pins m (up l)).Perm F.points)
  exact ⟨l,closed,⟨endpoint_perm r.top p src,
    endpoint_perm r.bottom q (closed.regular.shared.symm.trans src)⟩,u,ord⟩

end Qwe.Rauzy.PaperChord.Tour
