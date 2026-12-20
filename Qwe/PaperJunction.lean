import Qwe.PaperJunctionTable
import Qwe.PaperChord
import Qwe.NearReplay
import Qwe.NearCanonical

/-! §8.4. Move the parallel edges at an innermost chord to the
junction of paths 4 and 5. The two five-name projections below
carry ten distinct directed gap labels. Lifting the two words
leaves the other six lists of visits in precisely the same order. -/
namespace Qwe.Rauzy.PaperChord.Junction
open Select Promote Near Marked

private def gap (i : Nat) (b := false) : Signed.Row := [(.con i,b)]

private def top : Row :=
  [⟨1,false,gap 1⟩,⟨2,false,gap 2⟩,⟨3,false,gap 3⟩,⟨4,false,gap 4⟩,⟨5,false,gap 5⟩]

private def left : State :=
  (top,[⟨5,false,gap 6⟩,⟨3,true,gap 7⟩,⟨2,true,gap 8⟩,⟨4,true,gap 9⟩,⟨1,false,gap 10⟩])

private def right : State :=
  (top,[⟨5,false,gap 6⟩,⟨2,true,gap 7⟩,⟨4,true,gap 8⟩,⟨3,true,gap 9⟩,⟨1,false,gap 10⟩])

private def fromLeft : State :=
  ([⟨3,false,gap 1⟩,⟨4,true,gap 3⟩,⟨1,true,gap 4⟩,⟨2,false,gap 2⟩,⟨5,false,gap 5⟩],
   [⟨5,false,gap 6⟩,⟨4,false,gap 8⟩,⟨1,false,gap 9⟩,⟨2,false,gap 7 true⟩,⟨3,false,gap 10⟩])

private def fromRight : State :=
  ([⟨1,false,gap 1⟩,⟨3,true,gap 2⟩,⟨4,false,gap 4⟩,⟨2,false,gap 3 true⟩,⟨5,false,gap 5⟩],
   [⟨5,false,gap 6⟩,⟨3,false,gap 7⟩,⟨4,true,gap 9⟩,⟨2,false,gap 8⟩,⟨1,false,gap 10⟩])

private def Pair (s t : State) :=
  ∃ a b, Replay.play s a = some t ∧ Replay.play t b = some s ∧
    a.length ≤ 60 ∧ b.length ≤ 60

open Indexed
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem rep_left : Represents left 130
    (placed [(4,7),(6,9),(8,2),(3,5),(4,1)]) := by
  refine ⟨⟨rfl,?_,?_⟩,?_,⟨⟨?_,?_,?_⟩,⟨rfl,.refl _,.refl _⟩,⟨?_,?_⟩,
    ⟨_,_,_,_,rfl,rfl,?_⟩⟩,⟨?_,?_⟩⟩ <;> first | (unfold Diagram.Numbered.Fits; decide +kernel) | decide +kernel

private theorem rep_fromLeft : Represents fromLeft 148
    (placed [(5,3),(4,9),(8,7),(2,6),(8,1)]) := by
  refine ⟨⟨rfl,?_,?_⟩,?_,⟨⟨?_,?_,?_⟩,⟨rfl,.refl _,.refl _⟩,⟨?_,?_⟩,
    ⟨_,_,_,_,rfl,rfl,?_⟩⟩,⟨?_,?_⟩⟩ <;> first | (unfold Diagram.Numbered.Fits; decide +kernel) | decide +kernel

private theorem rep_right : Represents right 131
    (placed [(4,7),(6,2),(3,8),(9,5),(4,1)]) := by
  refine ⟨⟨rfl,?_,?_⟩,?_,⟨⟨?_,?_,?_⟩,⟨rfl,.refl _,.refl _⟩,⟨?_,?_⟩,
    ⟨_,_,_,_,rfl,rfl,?_⟩⟩,⟨?_,?_⟩⟩ <;> first | (unfold Diagram.Numbered.Fits; decide +kernel) | decide +kernel

private theorem rep_fromRight : Represents fromRight 148
    (placed [(8,7),(4,9),(2,6),(3,5),(8,1)]) := by
  refine ⟨⟨rfl,?_,?_⟩,?_,⟨⟨?_,?_,?_⟩,⟨rfl,.refl _,.refl _⟩,⟨?_,?_⟩,
    ⟨_,_,_,_,rfl,rfl,?_⟩⟩,⟨?_,?_⟩⟩ <;> first | (unfold Diagram.Numbered.Fits; decide +kernel) | decide +kernel

private theorem left_path : Pair left fromLeft := by
  refine ⟨_,_,realize rep_left ?_ [148] ?_ ?_,
    realize rep_fromLeft ?_ [129,129,130] ?_ ?_,?_,?_⟩ <;>
    (try simp only [PaperExchange.Five.Valid,lands]) <;> decide +kernel

private theorem right_path : Pair right fromRight := by
  refine ⟨_,_,realize rep_right ?_ [131,148] ?_ ?_,
    realize rep_fromRight ?_ [129,129,131] ?_ ?_,?_,?_⟩ <;>
    (try simp only [PaperExchange.Five.Valid,lands]) <;> decide +kernel

def Round (s t : State) :=
  ∃ as bs, Path s as t ∧ Path t bs s ∧ runs as ≤ 60 ∧ runs bs ≤ 60

private theorem lift {s t r w : State} {f : Nat → Nat} (d : Nat → Bool) (z : Expansion)
    (injection : ∀ i j, f i = f j → i = j) (trip : Pair s t)
    (first : expandState z (rename f d s) = r)
    (last : expandState z (rename f d t) = w) (valid : Valid r) : Round r w := by
  subst r w
  obtain ⟨a,b,h,k,l,n⟩ := trip
  obtain ⟨xs,p,u⟩ := Replay.path h
  obtain ⟨ys,q,v⟩ := Replay.path k
  obtain ⟨_,p',e⟩ := p.transport injection d
  obtain ⟨_,q',e'⟩ := q.transport injection d
  obtain ⟨_,p'',i,_⟩ := p'.lift z valid
  obtain ⟨_,q'',j,_⟩ := q'.lift z (p''.valid valid)
  refine ⟨_,_,p'',q'',?_,?_⟩
  · rw [i,runs_eq e]
    exact Nat.le_trans (runs_le_length _) (u ▸ l)
  · rw [j,runs_eq e']
    exact Nat.le_trans (runs_le_length _) (v ▸ n)

private def dirs (a b c d e : Cell) : Nat → Bool
  | 1 => a.sign
  | 2 => b.sign
  | 3 => c.sign
  | 4 => d.sign
  | _ => e.sign

private def table (a b c d e f g h i j : Contents) := Expansion.labels fun
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | 7 => g
  | 8 => h
  | 9 => i
  | _ => j

def first (P : Board) (x : Cell) (g : Signed.Row) : Board :=
  { P with V := x :: P.V, R := P.R ++ [⟨x.name,!x.sign,g⟩] }

def last (P : Board) (x : Cell) (g : Signed.Row) : Board :=
  { P with W := x :: P.W, S := P.S ++ [⟨x.name,!x.sign,g⟩] }

def leftDone (P : Board) (x : Cell) (g : Signed.Row) : Board :=
  { P with
    A := ⟨x.name,x.sign,P.A.gap⟩, B := ⟨P.C.name,!P.C.sign,x.gap⟩,
    C := ⟨P.A.name,!P.A.sign,P.C.gap⟩, W := P.W ++ [P.B],
    T := P.T ++ [⟨P.B.name,P.B.sign,Signed.bar g⟩] }

def rightDone (P : Board) (x : Cell) (g : Signed.Row) : Board :=
  { P with
    B := ⟨P.C.name,!P.C.sign,P.B.gap⟩, C := x,
    W := P.W ++ [⟨P.B.name,P.B.sign,Signed.bar P.C.gap⟩],
    T := P.T ++ [⟨P.B.name,P.B.sign,g⟩] }

private theorem five_names (P : Board) (v : Valid P.state) (x : Nat) (m : x ∈ P.extra) :
    [P.A.name,P.B.name,P.C.name,P.D.name,x].Nodup := by
  obtain ⟨nd,_,apart,_⟩ := P.partition v
  change (P.base ++ [x]).Nodup
  exact List.nodup_append.mpr ⟨nd,by simp,fun i a _ b eq =>
    apart i a ((eq.trans (List.mem_singleton.mp b)).symm ▸ m)⟩

set_option maxHeartbeats 2000000 in
theorem move_left (P : Board) (x : Cell) (g : Signed.Row) (v : Valid (first P x g).state) :
    Round (first P x g).state (leftDone P x g).state := by
  have nd : [P.A.name,P.B.name,x.name,P.C.name,P.D.name].Nodup := by
    have h : [P.A.name,P.B.name,P.C.name,P.D.name,x.name].Nodup :=
      five_names _ v x.name (by simp [first, Board.extra, names])
    simp at h ⊢
    grind
  obtain ⟨f,inj,_,eq⟩ := Sections.renumber (u := [1,2,3,4,5]) (by decide) nd rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  let z := table ⟨P.A.gap,P.U⟩ ⟨P.B.gap,[]⟩ ⟨x.gap,P.V⟩ ⟨P.C.gap,P.W⟩
    ⟨P.D.gap,[]⟩ ⟨P.gD,P.R⟩ ⟨g,[]⟩ ⟨P.gB,P.S⟩ ⟨P.gC,P.T⟩ ⟨P.gA,[]⟩
  refine lift (dirs P.A P.B x P.C P.D) z inj left_path ?_ ?_ v <;>
    simp [z,table,Expansion.labels,expandState,rename,dirs,Rauzy.paint,left,fromLeft,top,expandRow,
      enlarge,gap,first,leftDone,Board.state,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,
      Contents.rev,Contents.invert]

set_option maxHeartbeats 2000000 in
theorem move_right (P : Board) (x : Cell) (g : Signed.Row) (v : Valid (last P x g).state) :
    Round (last P x g).state (rightDone P x g).state := by
  have nd : [P.A.name,P.B.name,P.C.name,x.name,P.D.name].Nodup := by
    have h : [P.A.name,P.B.name,P.C.name,P.D.name,x.name].Nodup :=
      five_names _ v x.name (by simp [last, Board.extra, names])
    simp at h ⊢
    grind
  obtain ⟨f,inj,_,eq⟩ := Sections.renumber (u := [1,2,3,4,5]) (by decide) nd rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
  let z := table ⟨P.A.gap,P.U⟩ ⟨P.B.gap,P.V⟩ ⟨P.C.gap,[]⟩ ⟨x.gap,P.W⟩
    ⟨P.D.gap,[]⟩ ⟨P.gD,P.R⟩ ⟨P.gB,P.S⟩ ⟨g,[]⟩ ⟨P.gC,P.T⟩ ⟨P.gA,[]⟩
  refine lift (dirs P.A P.B P.C x P.D) z inj right_path ?_ ?_ v <;>
    simp [z,table,Expansion.labels,expandState,rename,dirs,Rauzy.paint,right,fromRight,top,expandRow,
      enlarge,gap,last,rightDone,Board.state,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,
      Contents.rev,Contents.invert]

end Qwe.Rauzy.PaperChord.Junction
