import Qwe.PaperPointStep
import Qwe.PaperType41Paths

/-! The junction in §8.4. Each leg uses the paths to and from the
representative in Finite check 23(1). Additional visits to vertices in
the same component restore literal variable names and orientations. -/
namespace Qwe.Rauzy.PaperChord.Junction.Indexed
open Diagram Diagram.Numbered Near Qwe.PaperExchange
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

private theorem join {x y : Nat} {u : List Bool} (h : PaperExchange.replay five4.c x u = y)
    (live : y ≠ 0) (v : List Bool) :
    PaperExchange.replay five4.c x (u ++ v) = PaperExchange.replay five4.c y v := by
  induction u generalizing x with
  | nil => exact congrArg (fun k => PaperExchange.replay five4.c k v) h
  | cons b u ih =>
    simp only [List.cons_append,PaperExchange.replay] at h ⊢
    split at h
    · exact False.elim (live h.symm)
    next ne => simp only [ne, ↓reduceIte]; exact ih h

def leg (i j : Nat) := (five4.routes i).1 ++ (five4.routes j).2

theorem leg_ok {i j : Nat} (a : five4.Valid i) (b : five4.Valid j) :
    PaperExchange.replay five4.c (five4.state i) (leg i j) = five4.state j := by
  obtain ⟨_,nz,h,k⟩ := Type41.via_component five4_verified.1 a b (type41_all a b)
  exact (join h nz _).trans k

def tour (i : Nat) : List Nat → List Bool
  | [] => []
  | j::js => leg i j ++ tour j js

theorem tour_ok {i : Nat} (a : five4.Valid i) (l : List Nat)
    (b : ∀ j ∈ l, five4.Valid j) :
    PaperExchange.replay five4.c (five4.state i) (tour i l) ≠ 0 := by
  induction l generalizing i with
  | nil => exact a.2
  | cons j l ih =>
    have hj := b j (List.mem_cons_self ..)
    rw [tour,join (leg_ok a hj) hj.2]
    exact ih hj fun k mk => b k (List.mem_cons_of_mem j mk)

private theorem cutAt {x y : Cell} {w u v : Row} (p : Win (x::w) (y::u) v)
    (nd : (names u).Nodup) : Replay.cut x y u = some v := by
  have idx {z : Cell} {l r : Row} (h : (names (l ++ z::r)).Nodup) :
      (names (l ++ z::r)).idxOf z.name = l.length := by
    rw [names,List.map_append,List.nodup_append] at h
    have no : z.name ∉ l.map Cell.name :=
      fun a => h.2.2 _ a _ (List.mem_cons_self ..) rfl
    simp [names,List.idxOf_append,no]
  cases p with
  | pos ne =>
    have i := idx nd
    dsimp at i
    simp [Replay.cut,i,ne]
  | neg ne =>
    have i := idx nd
    dsimp at i
    simp [Replay.cut,i,ne]

private theorem readTop {u v w : Row} (p : Win u v w) (nd : (names v).Nodup)
    (d : Distinct (u,w)) : Replay.top (u,v) = some (u,w) := by
  obtain ⟨a,b,l,r,h,k,ne⟩ := d
  change names u = a::l at h
  change names w = b::r at k
  cases u with
  | nil => contradiction
  | cons x u =>
    cases v with
    | nil => cases p
    | cons y v =>
      cases w with
      | nil => contradiction
      | cons z w =>
        have diff : x.name ≠ z.name := by
          simpa only [← (List.cons.inj h).1,← (List.cons.inj k).1] using ne
        simp [Replay.top,cutAt p (List.nodup_cons.mp nd).2,diff]

private theorem readStep {s t : State} {b : Bool} (v : Valid s) (h : Turn s b t) :
    Replay.step s b = some t := by
  cases h with
  | top w ok => exact readTop w (v.2.nodup v.1) ok
  | bottom w ok =>
    obtain ⟨x,y,u,z,h,k,ne⟩ := ok
    exact congrArg (Option.map Prod.swap) (readTop w v.1 ⟨y,x,z,u,k,h,ne.symm⟩)

theorem readPath {s t : State} {as : List Act} (v : Valid s) (p : Rauzy.Path s as t) :
    Replay.play s (as.map Prod.fst) = some t := by
  induction p with
  | nil => rfl
  | cons q _ ih =>
    rw [List.map_cons,Replay.play,readStep v q.1]
    exact ih (q.valid v)

def pt (i : Nat) : Point := some (i,false)
def number (x : Point) := (x.getD (0,false)).1
def placed (l : List (Nat × Nat)) : Place := fun i b =>
  let t := l[i-1]?.getD (0,0)
  pt (if b then t.2 else t.1)
def diagram (s : State) (m : Place) : Frame :=
  ⟨pt 0,Diagram.gaps m (pt 0) s.1,Diagram.gaps m (pt 0) s.2⟩
def Represents (s : State) (i : Nat) (m : Place) :=
  let F := diagram s m
  Labeling F number ∧ Fits F number five4.c ∧ Trace.Good F m s ∧
    Coordinates F number m s true (five4.state i)

/-- Only the literal endpoint is compared here. Existence of the
signed walk is supplied by the theorem on the numbered component. -/
def lands (s t : State) (bs : List Bool) :=
  ∀ x ∈ (Replay.play s bs).toList, x = t

theorem realize {s t : State} {i : Nat} {m : Place} (rep : Represents s i m)
    (a : five4.Valid i) (l : List Nat) (b : ∀ j ∈ l, five4.Valid j)
    (target : lands s t (tour i l)) : Replay.play s (tour i l) = some t := by
  obtain ⟨lab,ft,g,co⟩ := rep
  obtain ⟨u,as,p,e⟩ := (Numbered.path_iff lab ft g co _).mp (tour_ok a l b)
  have h := readPath g.v p
  rw [e] at h
  exact h.trans (congrArg some (target u (by rw [h]; exact List.mem_singleton_self _)))

end Qwe.Rauzy.PaperChord.Junction.Indexed
