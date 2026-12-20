import Qwe.ChainsContract
import Qwe.RootEquiv

/-! Separating the parallel pairs from the two labelled rows, with
one common index and one common orientation for each removed pair. -/
namespace Qwe.Rauzy.Marked.Cuts
open Diagram Chains.Distribution

variable {s : State} {F : Frame} {m : Place} {j : Bool} {x y : Point}

def parallel (F : Frame) (x : Point) := !freePoint F x

def read (F : Frame) (b : Bool) (x : Point) : Arc :=
  (x,partner (endpoints (F.row b)) x,Diagram.label (F.row b) x)

theorem read_eq {g : Signed.Row} (d : Displays F m s) (r : Regular F)
    (h : (x,y,g) ∈ F.row j) : read F j x = (x,y,g) := by
  have p := (d.gap_perfect r _).get
    (List.mem_map_of_mem (f := fun a : Arc => (a.1,a.2.1)) h)
  simp only [read,p,get_label (r.row_nodup _) h]

theorem read_mem (d : Displays F m s) (r : Regular F) (j : Bool) (hx : x ∈ F.points) :
    read F j x ∈ F.row j := by
  obtain ⟨⟨a,b,g⟩,h,e⟩ := List.mem_map.mp ((r.row_support j).mem_iff.mpr hx)
  change a = x at e
  subst a
  rw [read_eq d r h]
  exact h

theorem row (d : Displays F m s) (r : Regular F) (j : Bool) :
    (F.points.map (read F j)).Perm (F.row j) := by
  apply ((r.row_support j).symm.map (read F j)).trans
  rw [List.map_map]
  have e : (F.row j).map (read F j ∘ Prod.fst) = (F.row j).map id := by
    apply List.map_congr_left
    rintro ⟨a,b,g⟩ h
    exact read_eq d r h
  rw [e,List.map_id]

def pins (pin : Nat → Bool → Point) (l : List Nat) :=
  l.flatMap (fun i => [pin i false,pin i true])

def PairAt (F : Frame) (pin : Nat → Bool → Point) (i : Nat) :=
  pin i false ∈ F.points ∧ T F (pin i false) = pin i true ∧ B F (pin i false) = pin i true

theorem number (d : Displays F m s) (r : Regular F) (u : Row)
    (sub : gaps m F.root u ⊆ F.top) :
    ∃ pin k, pins pin (List.range k) =
      ((gaps m F.root u).map Prod.fst).filter (parallel F) ∧
      ∀ i ∈ List.range k, PairAt F pin i := by
  induction u with
  | nil => exact ⟨fun _ _ => none,0,rfl,by simp⟩
  | cons c u ih =>
    obtain ⟨pin,k,e,p⟩ := ih (fun _ h => sub (List.mem_append_right _ h))
    let a := exit m c
    let b := initial m F.root u
    have edge : (a,b,c.gap) ∈ F.row false := sub List.mem_cons_self
    have same : parallel F a = parallel F b := congrArg Bool.not (Count.partners d r edge)
    change ∃ pin k, pins pin (List.range k) =
      (a::b::(gaps m F.root u).map Prod.fst).filter (parallel F) ∧ _
    cases h : parallel F a with
    | false =>
      exact ⟨pin,k,by rw [List.filter_cons,List.filter_cons,←same,h]; simpa using e,p⟩
    | true =>
      let q : Nat → Bool → Point
        | 0 => fun f => if f then b else a
        | i+1 => pin i
      refine ⟨q,k+1,?_,?_⟩
      · rw [List.filter_cons,List.filter_cons,←same,h,List.range_succ_eq_map,pins,
          List.flatMap_cons,List.flatMap_map]
        change a :: b :: pins pin (List.range k) = _
        simp only [e,ite_true]
      · rw [List.range_succ_eq_map]
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · have top : T F a = b := (d.gap_perfect r false).get
            (List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) edge)
          have same : T F a = B F a := by simpa [parallel,freePoint] using h
          exact ⟨List.mem_map_of_mem (f := Prod.fst) edge,top,same.symm.trans top⟩
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
          exact p j hj

def kit (F : Frame) (p : Nat → Bool → Point) : Kit :=
  ⟨p,fun i => Diagram.label F.top (p i false),fun i => Diagram.label F.bottom (p i false)⟩

theorem pair_read {p : Nat → Bool → Point} {i : Nat} (d : Displays F m s) (r : Regular F)
    (ok : PairAt F p i) (j : Bool) :
    [read F j (p i false), read F j (p i true)] = (kit F p).arcs j i := by
  have here := read_mem d r j ok.1
  have eq : read F j (p i false) = (p i false,p i true,(kit F p).word j i) := by
    have f : partner (endpoints (F.row j)) (p i false) = p i true := by
      cases j
      · exact ok.2.1
      · exact ok.2.2
    rw [read,f]
    cases j <;> rfl
  rw [eq] at here ⊢
  rw [read_eq d r (d.reverse here)]
  rfl

theorem all_read {p : Nat → Bool → Point} {l : List Nat} (d : Displays F m s) (r : Regular F)
    (ok : ∀ i ∈ l, PairAt F p i) (j : Bool) :
    ((kit F p).points l).map (read F j) = l.flatMap ((kit F p).arcs j) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ([read F j (p i false),read F j (p i true)] ++
      ((kit F p).points l).map (read F j)) = (kit F p).arcs j i ++ l.flatMap ((kit F p).arcs j)
    rw [pair_read d r (ok i List.mem_cons_self),ih (fun k h => ok k (List.mem_cons_of_mem i h))]

def core (F : Frame) : Frame :=
  ⟨F.root,(F.points.filter (freePoint F)).map (read F false),
    (F.points.filter (freePoint F)).map (read F true)⟩

theorem absent (d : Displays F m s) (r : Regular F) (idx : Indexed F)
    {a b : Point} {g : Signed.Row} (e : (a,b,g) ∈ (core F).row j) :
    ¬marker F j g := by
  have eq : (core F).row j = (F.points.filter (freePoint F)).map (read F j) := by cases j <;> rfl
  rw [eq] at e
  obtain ⟨x,h,t⟩ := List.mem_map.mp e
  obtain ⟨mem,ne⟩ := List.mem_filter.mp h
  have hx : x = a := congrArg Prod.fst t
  subst x
  have arc := read_mem d r j mem
  rw [t] at arc
  rw [marker_source idx d r arc]
  simpa [freePoint] using ne

theorem present {p : Nat → Bool → Point} {i : Nat} (d : Displays F m s) (r : Regular F)
    (ok : PairAt F p i) (j e : Bool) : marker F j (directed ((kit F p).word j) (i,e)) := by
  have here := read_mem d r j ok.1
  have f : partner (endpoints (F.row j)) (p i false) = p i true := by
    cases j
    · exact ok.2.1
    · exact ok.2.2
  have eq : read F j (p i false) = (p i false,p i true,(kit F p).word j i) := by
    rw [read,f]
    cases j <;> rfl
  rw [eq] at here
  have mark : marker F j (Signed.bar ((kit F p).word j i)) :=
    ⟨_,_,d.reverse here,ok.2.1.trans ok.2.2.symm⟩
  cases e
  · exact (marker_bar d r).mp mark
  · exact mark

theorem arrange (d : Displays F m s) (r : Regular F) :
    ∃ M : Kit, ∃ l : List Nat, l.Nodup ∧
      Displays (M.insert (core F) l) m s ∧ Regular (M.insert (core F) l) ∧
      s.1.length = nonparallel F m s.1 + l.length ∧
      (∀ x ∈ M.points l, T F x = B F x) ∧
      ∀ i ∈ l, ∀ j e, marker F j (directed (M.word j) (i,e)) := by
  obtain ⟨p,k,eq,ok⟩ := number d r s.1 (fun _ h => d.top.mem_iff.mp h)
  let M := kit F p
  let l := List.range k
  have points : (M.points l).Perm (F.points.filter (parallel F)) := by
    change (pins p (List.range k)).Perm _
    rw [eq]
    exact (d.top.map Prod.fst).filter _
  have all : (M.points l ++ F.points.filter (freePoint F)).Perm F.points :=
    (points.append_right _).trans (by
      simpa [parallel] using List.filter_append_perm (parallel F) F.points)
  have rows (j : Bool) : ((M.insert (core F) l).row j).Perm (F.row j) := by
    have h := (all.map (read F j)).trans (row d r j)
    rw [List.map_append,show (M.points l).map (read F j) = l.flatMap (M.arcs j)
      from all_read d r ok j] at h
    cases j <;> exact h
  have dis : Displays (M.insert (core F) l) m s :=
    ⟨d.meet,d.top.trans (rows false).symm,d.bottom.trans (rows true).symm⟩
  have top := (rows false).map Prod.fst
  have bot := (rows true).map Prod.fst
  refine ⟨M,l,List.nodup_range,dis,
    ⟨top.symm.nodup r.top,bot.symm.nodup r.bottom,top.trans (r.shared.trans bot.symm)⟩,?_,?_,
    fun i hi => present d r (ok i hi)⟩
  · have len : (M.points l).length = 2*l.length := by
      suffices ∀ v, (M.points v).length = 2*v.length from this l
      intro v
      induction v with
      | nil => rfl
      | cons i u ih =>
        change (M.points u).length + 1 + 1 = _
        rw [ih,List.length_cons]; omega
    have count := all.length_eq
    rw [List.length_append,len,←List.countP_eq_length_filter,Count.double d r false,
      points_length d] at count
    change 2*l.length + 2*nonparallel F m s.1 = 2*s.1.length at count
    omega
  · intro x hx
    have e := (List.mem_filter.mp (points.mem_iff.mp hx)).2
    simpa [parallel,freePoint] using e

end Qwe.Rauzy.Marked.Cuts
