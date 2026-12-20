import Qwe.ShuffleStrand
import Qwe.MarkerStep

/-! A contracted top win and its two expanded chains. -/
namespace Qwe.Rauzy.Shuffle
open Chains

def replace (x : Cell) (n : Bool) (g : Signed.Row) : Cell := ⟨x.name,x.sign ^^ n,g⟩

structure Board where
  x : Cell
  y : Cell
  nx : Bool
  ny : Bool
  gx : Signed.Row
  gy : Signed.Row
  u : Row
  v : Row
  w : Row
  z : Row
  diff : x.name ≠ y.name

namespace Board
variable (c : Board)

def input : State :=
  (c.x :: (c.u ++ replace c.y c.ny c.gy :: c.v),
   c.y :: (c.w ++ replace c.x c.nx c.gx :: c.z))

def output : State :=
  (c.input.1,if c.nx then
    c.w ++ replace c.x true (Signed.bar c.y.gap) :: replace c.y true c.gx :: c.z
  else c.w ++ c.y :: replace c.x false c.gx :: c.z)

def strip : Prop := c.nx = false ∨ c.w ≠ []

theorem not_empty (ok : Distinct c.output) : c.strip := by
  by_cases neg : c.nx = false
  · exact .inl neg
  refine .inr (fun eq => ?_)
  obtain ⟨a,b,u,v,h,g,d⟩ := ok
  change names c.output.1 = _ at h
  change names c.output.2 = _ at g
  simp [output,input,names,replace,neg,eq] at h g
  exact d (h.1.symm.trans g.1)

def strand (D : Deck) (x : Cell) :=
  (Strand.mk (D.links x.name) (D.last x.name)).face x.sign

def handle (D : Deck) (x : Cell) (n : Bool) (g : Signed.Row) : Handle :=
  ⟨{(strand D x).last with gap := x.gap},n,g⟩

def layout (D : Deck) : Layout :=
  ⟨handle D c.x c.nx c.gx,handle D c.y c.ny c.gy,
    c.u.flatMap (D.read false),c.v.flatMap (D.read false),
    c.w.flatMap (D.read true),c.z.flatMap (D.read true)⟩

theorem initial (D : Deck) (x : Cell) (n : Bool) (g : Signed.Row) (b : Bool) :
    D.read b x = own b (handle D x n g) (strand D x).ps := by
  have h := (Strand.mk (D.links x.name) (D.last x.name)).reorient b x.sign x.gap
  simpa only [Deck.read,Strand.raw,chain,own,handle,strand] using h.symm

private theorem chain_tail (a : Bool) (p : Row) (x : Cell) (g h : Signed.Row) :
    chain a p {x with gap := h} g = chain a p x g := by
  cases a with
  | false => simp [chain]
  | true =>
    induction p generalizing g with
    | nil => rfl
    | cons c p ih => rw [chain,chain,ih]

theorem opposite (D : Deck) (x : Cell) (n : Bool) (g : Signed.Row) (b : Bool) :
    D.read b (replace x n g) = mate b (handle D x n g) (strand D x).ps := by
  simp only [mate,handle,chain_tail]
  exact ((Strand.mk (D.links x.name) (D.last x.name)).face_read b x.sign n g).symm

theorem expand_input (D : Deck) :
    D.expand c.input = (c.layout D).start (strand D c.x).ps (strand D c.y).ps := by
  simp only [Deck.expand,Chains.expand,input,List.flatMap_append,List.flatMap_cons,
    initial D c.x c.nx c.gx,initial D c.y c.ny c.gy,opposite,
    Layout.start,Layout.read,layout,row,List.nil_append,List.append_assoc]

theorem legal (D : Deck) (h : c.strip) : Legal (c.layout D) false := by
  rcases h with p|q
  · exact .inl p
  · right
    obtain ⟨x,t,e⟩ := List.exists_cons_of_ne_nil q
    change c.w.flatMap (D.read true) ≠ []
    have len := D.length true c.w
    rw [e,List.length_cons] at len
    rw [e]
    intro miss
    rw [miss,List.length_nil] at len
    omega

def heads (D : Deck) (r d : Links) (k : Nat) : Strand :=
  if k = c.x.name then (Strand.mk r (strand D c.x).last).face c.x.sign
  else if k = c.y.name then (Strand.mk d (strand D c.y).last).face c.y.sign
  else ⟨D.links k,D.last k⟩

def changeDeck (D : Deck) (r d : Links) : Deck :=
  ⟨fun k => (c.heads D r d k).ps, fun k => (c.heads D r d k).last⟩

theorem change_read (D : Deck) (r d : Links) (x : Cell) (b : Bool) :
    (c.changeDeck D r d).read b x = (c.heads D r d x.name).raw b x.sign x.gap := rfl

def Free (u : Row) := ∀ i ∈ names u, i ≠ c.x.name ∧ i ≠ c.y.name

private theorem pieces {x y : Cell} {u v : Row}
    (nd : (names (x::(u ++ y::v))).Nodup) :
    ∀ i ∈ names (u++v), i ≠ x.name ∧ i ≠ y.name := by
  simp only [names,List.map_cons,List.map_append,List.nodup_cons,List.nodup_append] at nd ⊢
  intro i hi
  obtain ⟨fresh,f,g,e⟩ := nd
  constructor
  · intro eq
    subst i
    simp at fresh hi
    grind
  · rcases List.mem_append.mp hi with a|a
    · exact e i a y.name List.mem_cons_self
    · exact fun h => g.1 (h ▸ a)

theorem free (v : Valid c.input) :
    c.Free c.u ∧ c.Free c.v ∧ c.Free c.w ∧ c.Free c.z := by
  have l := pieces (x := c.x) (y := replace c.y c.ny c.gy) (u := c.u) (v := c.v) v.1
  have r := pieces (x := c.y) (y := replace c.x c.nx c.gx) (u := c.w) (v := c.z) (v.2.nodup v.1)
  simp only [names,List.map_append] at l r
  exact ⟨fun i hi => l i (List.mem_append_left _ hi),
    fun i hi => l i (List.mem_append_right _ hi),
    fun i hi => (r i (List.mem_append_left _ hi)).symm,
    fun i hi => (r i (List.mem_append_right _ hi)).symm⟩

theorem same (D : Deck) (r d : Links) (b : Bool) (u : Row) (h : c.Free u) :
    u.flatMap ((c.changeDeck D r d).read b) = u.flatMap (D.read b) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih (fun i m => h i (List.mem_cons_of_mem _ m)),
      change_read,heads]
    obtain ⟨l,k⟩ := h x.name List.mem_cons_self
    rw [ite_eq_right l,ite_eq_right k]; rfl

theorem readX (D : Deck) (r d : Links) (b : Bool) (e : Bool) (g : Signed.Row) :
    (c.changeDeck D r d).read b (replace c.x e g) =
      chain e (atoms b r) (strand D c.x).last g := by
  rw [change_read,replace,heads]
  simp only [↓reduceIte,Strand.face_read]
  cases c.x.sign <;> simp [Strand.raw]

theorem readY (D : Deck) (r d : Links) (b : Bool) (e : Bool) (g : Signed.Row) :
    (c.changeDeck D r d).read b (replace c.y e g) =
      chain e (atoms b d) (strand D c.y).last g := by
  rw [change_read,replace,heads,ite_eq_right c.diff.symm,ite_eq_left rfl]
  simp only [Strand.face_read]
  cases c.y.sign <;> simp [Strand.raw]

theorem expand_output (D : Deck) (r d : Links) (v : Valid c.input) :
    (c.changeDeck D r d).expand c.output = (c.layout D).finish false d r := by
  have eX (b : Bool) : (c.changeDeck D r d).read b c.x =
      chain false (atoms b r) (strand D c.x).last c.x.gap := by
    simpa [replace] using c.readX D r d b false c.x.gap
  have eY (b : Bool) : (c.changeDeck D r d).read b c.y =
      chain false (atoms b d) (strand D c.y).last c.y.gap := by
    simpa [replace] using c.readY D r d b false c.y.gap
  obtain ⟨u',v',w',z'⟩ := c.free v
  apply Prod.ext
  · simp only [Deck.expand,Chains.expand,output,input,List.flatMap_cons,List.flatMap_append,
      same c D r d _ _ u',same c D r d _ _ v',eX,readY,layout,Layout.finish,row,mate,
      handle,chain_tail,own,List.append_nil,List.append_assoc,chain,Bool.false_eq_true,↓reduceIte]
  · cases h : c.nx <;>
      simp only [Deck.expand,Chains.expand,output,h,↓reduceIte,Bool.false_eq_true,List.flatMap_cons,
        List.flatMap_append,same c D r d _ _ w',same c D r d _ _ z',readX,readY,eY,
        layout,Layout.finish,final,handle,result,chain_tail,List.append_assoc,Bool.not_false]

theorem cut {x y : Cell} {u w : Row} (ne : x.name ≠ y.name) (v : Valid (x::u,y::w)) :
    ∃ p q ny gy, u = p ++ replace y ny gy :: q := by
  have mem := v.2.mem_iff.mpr (show y.name ∈ names (y::w) from List.mem_cons_self)
  have tail : y.name ∈ names u := (List.mem_cons.mp mem).resolve_left ne.symm
  obtain ⟨⟨i,b,g⟩,m,e⟩ := List.mem_map.mp tail
  obtain ⟨p,q,e'⟩ := List.mem_iff_append.mp m
  change i = y.name at e
  subst i
  exact ⟨p,q,y.sign ^^ b,g,by simp [e',replace]⟩

theorem of_turn {s t : State} (h : Turn s false t) (v : Valid s) :
    ∃ c : Board, s = c.input ∧ t = c.output := by
  cases h with
  | top a _ =>
    cases a with
    | @pos x y gx u w z ne =>
      obtain ⟨p,q,ny,gy,rfl⟩ := cut ne v
      exact ⟨⟨x,y,false,ny,gx,gy,p,q,w,z,ne⟩,
        by simp [input,replace],by simp [input,output,replace]⟩
    | @neg x y gx u w z ne =>
      obtain ⟨p,q,ny,gy,rfl⟩ := cut ne v
      exact ⟨⟨x,y,true,ny,gx,gy,p,q,w,z,ne⟩,
        by simp [input,replace],by simp [input,output,replace]⟩
end Board
end Qwe.Rauzy.Shuffle
