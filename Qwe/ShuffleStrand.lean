import Qwe.ChainsSigned
import Qwe.ShuffleLegal

/-! Represent each chain in the direction of the head of the contracted
variable. The two readings of a marker are carried with its place in the
chain when the reference direction is reversed. -/
namespace Qwe.Rauzy.Shuffle
open Chains

structure Strand where
  ps : Links
  last : Cell

namespace Strand

def rev : Links → Cell → Strand
  | [],t => ⟨[],⟨t.name,!t.sign,[]⟩⟩
  | x::p,t =>
    let h := rev p t
    ⟨h.ps ++ [⟨h.last.name,h.last.sign,Signed.bar x.top,Signed.bar x.bottom⟩],
      ⟨x.name,!x.sign,[]⟩⟩

def face (X : Strand) (e : Bool) := if e then rev X.ps X.last else X
def raw (X : Strand) (b e : Bool) (g : Signed.Row) := chain e (atoms b X.ps) X.last g
def gaps (b : Bool) (p : Links) := p.map (fun i => if b then i.bottom else i.top)
def invert (gs : List Signed.Row) := gs.reverse.map Signed.bar
def dir (gs : List Signed.Row) (e : Bool) := if e then invert gs else gs

theorem read_gaps (X : Strand) (b e : Bool) (g : Signed.Row) :
    Deck.readings (X.raw b e g) = dir (gaps b X.ps) e ++ [g] := by
  rw [raw,Deck.read_chain_gaps]
  simp [Deck.readings,atoms,List.map_map,Function.comp_def,project,gaps,dir,invert]

theorem reverse (p : Links) (t : Cell) (b : Bool) (g : Signed.Row) :
    (rev p t).raw b false g = chain true (atoms b p) t g := by
  induction p generalizing g with
  | nil => rfl
  | cons a p ih =>
    have eq := ih (Signed.bar (project b a).gap)
    simp only [raw,chain] at eq
    rw [show atoms b (a::p) = project b a :: atoms b p by rfl,chain,←eq]
    cases b <;> simp [rev,raw,chain,atoms,project]

theorem reorient (X : Strand) (b e : Bool) (g : Signed.Row) :
    (X.face e).raw b false g = X.raw b e g := by
  cases e
  · rfl
  · exact reverse _ _ _ _

theorem face_gaps (X : Strand) (b e : Bool) :
    gaps b (X.face e).ps = dir (gaps b X.ps) e := by
  have h := congrArg Deck.readings (X.reorient b e [])
  rw [read_gaps,read_gaps] at h
  exact List.append_cancel_right h

theorem turn_back (gs : List Signed.Row) : invert (invert gs) = gs := by
  simp [invert,List.map_reverse,List.map_map,Function.comp_def]

theorem orient (xs : List Signed.Row) (e f : Bool) : dir (dir xs e) f = dir xs (e ^^ f) := by
  cases e <;> cases f <;> simp [dir,turn_back]

theorem row_eq {u v : Row} (pins : Deck.pins u = Deck.pins v)
    (gaps : Deck.readings u = Deck.readings v) : u = v := by
  induction u generalizing v with
  | nil => simpa [Deck.readings] using gaps.symm
  | cons a u ih =>
    cases v with
    | nil => cases pins
    | cons b v =>
      obtain ⟨h,t⟩ := List.cons.inj pins
      obtain ⟨g,r⟩ := List.cons.inj gaps
      obtain ⟨i,s⟩ := Prod.mk.inj h
      have ab : a = b := by cases a; cases b; simp_all
      rw [ab,ih t r]

theorem back (X : Strand) (b : Bool) (g : Signed.Row) :
    (X.face true).raw b true g = X.raw b false g := by
  apply row_eq
  · have hh := congrArg Deck.pins (X.reorient b true g)
    simp only [raw,Deck.read_chain_pins,Bool.false_eq_true,↓reduceIte] at hh ⊢
    rw [hh,Signed.bar_bar]
  · rw [read_gaps,read_gaps,face_gaps,orient]
    rfl

theorem face_read (X : Strand) (b e f : Bool) (g : Signed.Row) :
    (X.face e).raw b f g = X.raw b (e ^^ f) g := by
  cases e <;> cases f
  · rfl
  · rfl
  · exact X.reorient b true g
  · exact X.back b g
end Strand

end Qwe.Rauzy.Shuffle
