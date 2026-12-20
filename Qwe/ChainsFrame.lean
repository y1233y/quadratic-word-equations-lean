import Qwe.ChainsSigned
import Qwe.Matching

/-! Expansion on fixed points (§13.1). A marker joins two private
points, carrying a top label and a bottom label. Splitting a variable
at a list of markers joins its old ends to the first and last markers
and successive markers to one another. -/
namespace Qwe.Rauzy.Chains.Distribution

open Shuffle Diagram

structure Kit where
  pin : Nat → Bool → Point
  top : Nat → Signed.Row
  bottom : Nat → Signed.Row

namespace Kit
variable (M : Kit)

def first (p : Marker) := M.pin p.1 p.2
def last (p : Marker) := M.pin p.1 (!p.2)
def word (b : Bool) := if b then M.bottom else M.top

def arcs (b : Bool) (i : Nat) := both (M.pin i false) (M.pin i true) (M.word b i)

def along (b : Bool) (q : List Marker) := (q.map Prod.fst).flatMap (M.arcs b)

theorem marker (b : Bool) (p : Marker) :
    (both (M.first p) (M.last p) (directed (M.word b) p)).Perm (M.arcs b p.1) := by
  rcases p with ⟨i,d⟩
  cases d
  · exact .rfl
  · exact both_reverse ..

def attach (i : Nat) (a z : Point) : List Marker → List (Nat × Pair)
  | [] => [(2*i,a,z)]
  | p::ps => (2*p.1+1,a,M.first p) :: attach i (M.last p) z ps

def wire (m : Place) (l : Distribution) (i : Nat) :=
  M.attach i (m i false) (m i true) (l i)

def cables (m : Place) (l : Distribution) (ns : List Nat) := ns.flatMap (M.wire m l)

def agrees (n : Place) (b : List (Nat × Pair)) :=
  ∀ x a z, (x,a,z) ∈ b → n x false = a ∧ n x true = z

def placement (b : List (Nat × Pair)) : Place :=
  fun x d => let a := (b.lookup x).getD (none,none)
             if d then a.2 else a.1

theorem placement_ok {b : List (Nat × Pair)} (nd : (b.map Prod.fst).Nodup) :
    agrees (placement b) b := by
  intro x a z h
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp h
  have ok : (v ++ (x,a,z)::w).lookup x = some (a,z) := by
    refine List.lookup_eq_some_iff.mpr ⟨v,w,rfl,?_⟩
    rw [List.map_append] at nd
    intro p hp
    have ne : p.1 ≠ x := (List.nodup_append.mp nd).2.2 _
      (List.mem_map_of_mem hp) _ List.mem_cons_self
    simpa using ne.symm
  simp [placement,ok]

theorem names_attach (i : Nat) (a z : Point) (ps : List Marker) :
    (M.attach i a z ps).map Prod.fst = ps.map (fun p => 2*p.1+1) ++ [2*i] := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [attach,ih]

theorem names_cables (m : Place) (l : Distribution) (ns : List Nat) :
    (M.cables m l ns).map Prod.fst = ns.flatMap (deck l M.top M.bottom).table := by
  simp only [cables,List.map_flatMap,wire,names_attach]
  apply congrArg (fun f => ns.flatMap f)
  funext i
  simp [deck,Deck.table,link,List.map_map,Function.comp_def]

private theorem initial_append (m : Place) (z : Point) (u v : Row) :
    initial m z (u ++ v) = initial m (initial m z v) u := by
  cases u <;> rfl

private theorem slide {α : Type} (x y z : List α) : (x ++ y ++ z).Perm (x ++ z ++ y) := by
  rw [List.append_assoc,List.append_assoc]
  exact (List.perm_append_comm ..).append_left _

def subread (b d : Bool) (i : Nat) (ps : List Marker) (g : Signed.Row) :=
  chain d (atoms b (ps.map (link M.top M.bottom))) ⟨2*i,false,[]⟩ g

variable {n : Place} {i : Nat} {a z : Point} {ps : List Marker}

theorem read_wire (b d : Bool) (e : agrees n (M.attach i a z ps))
    (r : Point) (g : Signed.Row) :
    let block := M.subread b d i ps g
    initial n r block = (if d then z else a) ∧
      (gaps n r block).Perm (M.along b ps ++ both (if d then a else z) r g) := by
  induction ps generalizing a r g with
  | nil =>
    obtain ⟨na,nz⟩ := e (2*i) a z List.mem_cons_self
    cases d <;> simp [subread,atoms,chain,initial,gaps,entry,exit,na,nz,along]
  | cons p ps ih =>
    obtain ⟨na,nz⟩ := e (2*p.1+1) a (M.first p) List.mem_cons_self
    have tail : agrees n (M.attach i (M.last p) z ps) :=
      fun _ _ _ h => e _ _ _ (List.mem_cons_of_mem _ h)
    let y : Cell := ⟨2*p.1+1,false,directed (M.word b) p⟩
    have head : project b (link M.top M.bottom p) = y := by
      cases b <;> rfl
    cases d
    · have eq : M.subread b false i (p::ps) g = y :: M.subread b false i ps g := by
        simp [subread,atoms,chain,head]
      obtain ⟨first,body⟩ := ih tail r g
      change initial n r (M.subread b false i ps g) = M.last p at first
      dsimp only
      rw [eq,gaps,first]
      refine ⟨na,?_⟩
      change (both (n (2*p.1+1) true) (M.last p) (directed (M.word b) p) ++ _).Perm
        ((M.arcs b p.1 ++ M.along b ps) ++ _)
      rw [nz,List.append_assoc]
      exact (M.marker b p).append body
    · let c : Cell := ⟨2*p.1+1,true,g⟩
      let V := M.subread b true i ps (Signed.bar y.gap)
      have eq : M.subread b true i (p::ps) g = V ++ [c] := by
        simp [subread,V,atoms,chain,head,c,y]
      obtain ⟨first,body⟩ := ih tail (M.first p) (Signed.bar y.gap)
      dsimp only
      rw [eq,initial_append,gaps_append]
      have ie : initial n r [c] = M.first p := nz
      rw [ie]
      refine ⟨first,?_⟩
      have rev := (both_reverse (M.first p) (M.last p) (directed (M.word b) p)).trans
        (M.marker b p)
      have small : gaps n r [c] = both a r g := by simp [gaps,exit,initial,c,na]
      rw [small]
      have tr : (gaps n (M.first p) V).Perm (M.arcs b p.1 ++ M.along b ps) :=
        body.trans (((List.Perm.refl _).append rev).trans (List.perm_append_comm ..))
      exact tr.append_right _

variable {l : Distribution} {m : Place} {u : Row} {F : Frame} {s : State}

theorem read_row (b : Bool) (r : Point) (e : agrees n (M.cables m l (names u))) :
    let out := u.flatMap ((deck l M.top M.bottom).read b)
    initial n r out = initial m r u ∧
    (gaps n r out).Perm (M.along b ((names u).flatMap l) ++ gaps m r u) := by
  induction u with
  | nil => exact ⟨rfl,.rfl⟩
  | cons x u ih =>
    have e1 : agrees n (M.wire m l x.name) :=
      fun _ _ _ h => e _ _ _ (List.mem_append_left _ h)
    have e2 : agrees n (M.cables m l (names u)) :=
      fun _ _ _ h => e _ _ _ (List.mem_append_right _ h)
    obtain ⟨first,body⟩ := ih e2
    obtain ⟨lead,cell⟩ := M.read_wire b x.sign e1 (initial m r u) x.gap
    let f := (deck l M.top M.bottom).read b
    have entry : initial n (initial m r u) (f x) = Diagram.entry m x := by
      exact lead.trans (by unfold Diagram.entry; cases x.sign <;> rfl)
    have edge : (gaps n (initial m r u) (f x)).Perm
        (M.along b (l x.name) ++ both (exit m x) (initial m r u) x.gap) := by
      rw [exit,show m x.name (!x.sign) = if x.sign then m x.name false else m x.name true by
        cases x.sign <;> rfl]
      exact cell
    dsimp only
    rw [List.flatMap_cons,initial_append,gaps_append,first]
    refine ⟨entry, (edge.append body).trans ?_⟩
    simp only [along,names,List.map_cons,List.flatMap_cons,List.map_append,List.flatMap_append,
      gaps,List.append_assoc]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc]
    exact (List.perm_append_comm ..).append_right _

/-- Attaching arbitrary parallel edges to the frame. -/
def insert (F : Frame) (ids : List Nat) : Frame :=
  ⟨F.root,ids.flatMap (M.arcs false) ++ F.top,ids.flatMap (M.arcs true) ++ F.bottom⟩

def Matches (l : Distribution) (u : Row) (ids : List Nat) :=
  (((names u).flatMap l).map Prod.fst).Perm ids

theorem display (v : Valid s) (h : Displays F m s) {ids : List Nat} (nd : ids.Nodup)
    (w : Matches l s.1 ids) :
    ∃ n, Displays (M.insert F ids) n ((deck l M.top M.bottom).expand s) := by
  have old : Unique l s.1 := w.symm.nodup nd
  have sep := old.disjoint M.top M.bottom v.1
  have ok := placement_ok (b := M.cables m l (names s.1)) (by
    rw [M.names_cables]
    exact sep)
  let n := placement (M.cables m l (names s.1))
  have ok' : agrees n (M.cables m l (names s.2)) := by
    intro x a z mem
    exact ok x a z ((v.2.flatMap_right (M.wire m l)).mem_iff.mpr mem)
  obtain ⟨i,p⟩ := M.read_row false F.root ok
  obtain ⟨j,q⟩ := M.read_row true F.root ok'
  have wb := ((v.2.symm.flatMap_right l).map Prod.fst).trans w
  exact ⟨n,i.trans (h.meet.trans j.symm),
    p.trans ((w.flatMap_right _).append h.top),
    q.trans ((wb.flatMap_right _).append h.bottom)⟩

def points (ids : List Nat) := ids.flatMap (fun i => [M.pin i false,M.pin i true])

theorem insert_support (b : Bool) (ids : List Nat) (F : Frame) :
    (((M.insert F ids).row b).map Prod.fst) =
      M.points ids ++ ((F.row b).map Prod.fst) := by
  cases b <;> simp [insert,Frame.row,points,List.map_flatMap,arcs,both]

theorem regular (h : Regular F) {ids : List Nat}
    (free : (M.points ids ++ F.points).Nodup) : Regular (M.insert F ids) := by
  have eq : ((M.insert F ids).top.map Prod.fst).Perm ((M.insert F ids).bottom.map Prod.fst) := by
    change (((M.insert F ids).row false).map Prod.fst).Perm (((M.insert F ids).row true).map Prod.fst)
    rw [M.insert_support false ids F,M.insert_support true ids F]
    exact h.shared.append_left _
  have top : ((M.insert F ids).top.map Prod.fst).Nodup := by
    change (((M.insert F ids).row false).map Prod.fst).Nodup
    rw [M.insert_support]
    exact free
  exact ⟨top,eq.nodup top,eq⟩

theorem parallel (h : Regular F) {ids : List Nat}
    (free : (M.points ids ++ F.points).Nodup) (v : Valid s)
    (dis : Displays F m s) (nd : ids.Nodup) (w : Matches l s.1 ids) (hi : i ∈ ids) :
    T (M.insert F ids) (M.pin i false) = M.pin i true ∧
      B (M.insert F ids) (M.pin i false) = M.pin i true := by
  obtain ⟨n,showing⟩ := M.display v dis nd w
  have reg := M.regular h free
  have one (b : Bool) : partner (endpoints ((M.insert F ids).row b)) (M.pin i false) =
      M.pin i true := by
    apply (showing.gap_perfect reg b).get
    apply List.mem_map.mpr
    refine ⟨(M.pin i false,M.pin i true,M.word b i),?_,rfl⟩
    have hit : (M.pin i false,M.pin i true,M.word b i) ∈ ids.flatMap (M.arcs b) :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩
    cases b <;> exact List.mem_append_left _ hit
  exact ⟨one false,one true⟩

end Kit
end Qwe.Rauzy.Chains.Distribution
