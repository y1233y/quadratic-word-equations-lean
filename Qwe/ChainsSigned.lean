import Qwe.Chains
import Qwe.ShuffleDefs

/-! A chain has a terminal variable and one signed variable before
each marker. The top and bottom readings share the variables and may
carry distinct words on the two sides of a marker. -/
namespace Qwe.Rauzy.Chains
open Shuffle

structure Deck where
  links : Nat → Links
  last : Nat → Cell

namespace Deck
variable (D : Deck) {s : State} {u : Row}

def table (i : Nat) := (D.links i).map Link.name ++ [(D.last i).name]
def read (b : Bool) (x : Cell) : Row :=
  chain x.sign (atoms b (D.links x.name)) (D.last x.name) x.gap
def expand (s : State) : State := Chains.expand s (D.read false) (D.read true)
def markers (u : Row) := (names u).flatMap D.links

def Disjoint (u : Row) : Prop := ((names u).flatMap D.table).Nodup

theorem reads (b : Bool) (u : Row) : Reads D.table (D.read b) u := by
  intro x _
  rw [read,chain_names,names_atoms,table]
  split
  · exact List.reverse_perm _
  · exact .rfl

theorem disjoint_of_expanded (v : Valid (D.expand s)) : D.Disjoint s.1 :=
  (D.reads false s.1).perm.nodup v.1

theorem model (h : D.Disjoint s.1) : Model s D.table (D.read false) (D.read true) := by
  exact ⟨⟨fun i _ => by simp [table],h⟩,D.reads _ _,D.reads _ _⟩

theorem valid (v : Valid s) (h : D.Disjoint s.1) : Valid (D.expand s) :=
  (D.model (s := s) h).valid v

theorem distinct (v : Valid s) (d : Distinct s) (h : D.Disjoint s.1) : Distinct (D.expand s) :=
  (D.model (s := s) h).distinct v d

theorem irred_iff (v : Valid s) (d : Distinct s) (h : D.Disjoint s.1) :
    Irred (D.expand s) ↔ Irred s :=
  (D.model (s := s) h).irred_iff v d

theorem length (b : Bool) (u : Row) :
    (u.flatMap (D.read b)).length = u.length + (D.markers u).length := by
  have eq := (D.reads b u).perm.length_eq
  rw [names,List.length_map] at eq
  rw [eq]
  clear eq
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [markers,names,List.map_cons,List.flatMap_cons,List.length_cons,
      List.length_append] at ih ⊢
    simp only [table,List.length_append,List.length_map,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem markers_perm (v : Valid s) : (D.markers s.1).Perm (D.markers s.2) :=
  v.2.flatMap_right D.links

theorem expanded_length (s : State) :
    (D.expand s).1.length = s.1.length + (D.markers s.1).length := D.length false s.1

def readings (p : Row) : List Signed.Row := p.map Cell.gap
def pins (p : Row) : List (Nat × Bool) := p.map fun c => (c.name,c.sign)

theorem read_chain_gaps (b : Bool) (p : Row) (t : Cell) (g : Signed.Row) :
    readings (chain b p t g) =
      (if b then (readings p).reverse.map Signed.bar else readings p) ++ [g] := by
  cases b with
  | false => simp [readings,chain]
  | true =>
    induction p generalizing g with
    | nil => rfl
    | cons x p ih =>
      simp only [readings,chain,List.map_append,List.map_cons,List.map_nil,
        List.reverse_cons] at ih ⊢
      rw [ih]
      simp

theorem read_chain_pins (b : Bool) (p : Row) (t : Cell) (g : Signed.Row) :
    pins (chain b p t g) =
      let us := pins p ++ [(t.name,t.sign)]
      if b then Signed.bar us else us := by
  cases b with
  | false => simp [pins,chain]
  | true =>
    induction p generalizing g with
    | nil => rfl
    | cons x p ih =>
      simp only [pins,chain,List.map_append,List.map_cons,List.map_nil] at ih ⊢
      rw [ih]
      simp [Signed.bar]

theorem pins_atoms (b : Bool) (p : Links) :
    pins (atoms b p) = p.map (fun i => (i.name,i.sign)) := by
  simp [pins,atoms,List.map_map,Function.comp_def,project]

theorem read_pins (b : Bool) (x : Cell) :
    pins (D.read b x) =
      let t := D.last x.name
      let us := (D.links x.name).map (fun i => (i.name,i.sign)) ++ [(t.name,t.sign)]
      if x.sign then Signed.bar us else us := by
  rw [read,read_chain_pins,pins_atoms]

theorem read_gaps (b : Bool) (x : Cell) :
    readings (D.read b x) =
      let gs := (D.links x.name).map (fun i => if b then i.bottom else i.top)
      (if x.sign then gs.reverse.map Signed.bar else gs) ++ [x.gap] := by
  rw [read,read_chain_gaps]
  simp [readings,atoms,project,List.map_map,Function.comp_def]

theorem combine (ns : List Nat) :
    (ns.flatMap D.table).Perm (((ns.flatMap D.links).map Link.name) ++
      ns.map (fun i => (D.last i).name)) := by
  induction ns with
  | nil => exact .nil
  | cons i ns ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_cons,table,
      List.append_assoc,List.append_assoc,List.singleton_append]
    exact (List.Perm.cons _ ih |>.trans List.perm_middle.symm).append_left _

end Deck

abbrev Marker := Nat × Bool
abbrev Distribution := Nat → List Marker

namespace Distribution

def directed (lab : Nat → Signed.Row) (p : Marker) : Signed.Row :=
  if p.2 then Signed.bar (lab p.1) else lab p.1

def link (top bottom : Nat → Signed.Row) (p : Marker) : Link :=
  ⟨2*p.1+1,false,directed top p,directed bottom p⟩

/-- Every marker receives a private odd auxiliary name, and the last
variable of each chain has an even name. -/
def deck (lists : Distribution) (top bottom : Nat → Signed.Row) : Deck :=
  ⟨fun i => (lists i).map (link top bottom), fun i => ⟨2*i,false,[]⟩⟩

def Unique (lists : Distribution) (u : Row) :=
  (((names u).flatMap lists).map Prod.fst).Nodup

variable {lists : Distribution} (top bottom : Nat → Signed.Row) {s : State} {u : Row}

theorem Unique.disjoint (unique : Unique lists u) (nd : (names u).Nodup) :
    (deck lists top bottom).Disjoint u := by
  let D := deck lists top bottom
  apply (D.combine (names u)).symm.nodup
  have odd : ((names u).flatMap D.links).map Link.name =
      (((names u).flatMap lists).map Prod.fst).map (fun i => 2*i+1) := by
    simp only [D,deck,List.map_flatMap,List.map_map,Function.comp_def,link]
  rw [odd,List.nodup_append]
  refine ⟨List.Pairwise.map _ ?_ unique,List.Pairwise.map _ ?_ nd,?_⟩
  · intro a b ne eq
    exact ne (by omega)
  · intro a b ne eq
    change 2*a = 2*b at eq
    exact ne (by omega)
  · intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    change 2*i+1 = 2*j at eq
    omega

theorem directed_flip (lab : Nat → Signed.Row) (p : Marker) :
    directed lab (p.1,!p.2) = Signed.bar (directed lab p) := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [directed]

theorem words (lists : Distribution) (b : Bool) (x : Cell) :
    Deck.readings ((deck lists top bottom).read b x) =
      let ps := lists x.name
      (if x.sign then Signed.bar ps else ps).map (directed (if b then bottom else top)) ++
        [x.gap] := by
  rw [Deck.read_gaps]
  cases eq : x.sign <;> cases b <;>
    simp [deck,link,Signed.bar,List.map_map,List.map_reverse,Function.comp_def,
      directed_flip]

theorem expansion (v : Valid s) (d : Distinct s) (unique : Unique lists s.1) :
    let t := (deck lists top bottom).expand s
    Valid t ∧ Distinct t ∧ (Irred t ↔ Irred s) ∧
      t.1.length = s.1.length + ((names s.1).flatMap lists).length := by
  let D := deck lists top bottom
  have ok := unique.disjoint top bottom v.1
  refine ⟨D.valid v ok,D.distinct v d ok,D.irred_iff v d ok,?_⟩
  change (D.expand s).1.length = _
  rw [D.expanded_length,Deck.markers]
  have eq : (names s.1).flatMap D.links =
      ((names s.1).flatMap lists).map (link top bottom) := by
    rw [List.map_flatMap]; rfl
  rw [eq,List.length_map]

end Distribution
end Qwe.Rauzy.Chains
