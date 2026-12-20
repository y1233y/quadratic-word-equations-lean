import Qwe.PaperExchangeGraph

/-! The supplementary tests and class statistics in Appendix A.2. -/
namespace Qwe.PaperExchange

/-- Read an alternating row, recording each ordered variable. -/
def readRow (f m : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | i+1, x, y =>
    let z := atPt f y
    (x,y) :: readRow f m i z (atPt m z)

def inversions : List Nat → Nat
  | [] => 0
  | x::xs => (xs.filter (· < x)).length + inversions xs

/-- Use the same order on all variables in both rows. Relative
permutation parity is the sum of the two row parities. Each sign
disagreement contributes one, counted by the two directions w.r.t.
the increasing orientation on each unordered pair of endpoints. -/
def rowWeight (f m n x y : Nat) :=
  let r := readRow f m n x y
  inversions (r.map fun p => edge p.1 p.2) +
    inversions (r.map fun p => min p.2 (atPt f p.2)) +
    (r.filter fun p => p.2 < p.1).length

def parity (c : Board) (s : Nat) :=
  let h := atPt (hi s) (lo s)
  (rowWeight c.t (hi (swap s)) c.n h (lo s) +
   rowWeight c.b (hi s) c.n h (lo (hi s))) % 2

def normalized (c : Board) (s : Nat) : List Nat :=
  let h := atPt (hi s) (lo s)
  let top := readRow c.t (hi (swap s)) c.n h (lo s)
  let bot := readRow c.b (hi s) c.n h (lo (hi s))
  bot.map fun p =>
    if top.contains p then top.idxOf p + 1 else 16 + (top.idxOf (p.2,p.1) + 1)

theorem thirteen_rows :
    (((edges 5).filter fun e => five5.state e != 0).map
      (fun e => normalized five5.c (five5.state e))).eraseDups.length = 13 := by
  decide +kernel

/-- Which of the eight paths traverse e? Walk the original matching
through deleted pairs until the next surviving endpoint. -/
def traverses (m j e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | d+1, x =>
    let y := atPt m x
    let z := atPt j y
    z != 0 && (edge y z == e || traverses m j e d z)

def pathsOf (c : Board) (u : Pairs) (e : Nat) : List Nat :=
  match contract c u with
  | none => []
  | some d =>
    let os := root d
    ((List.range 8).filter fun i =>
      traverses (if i%2 = 0 then c.t else c.b) (joins u) e u.length
        (os[i]?.getD 0)).map (· + 1)

def diffThree (c : Board) (u : Pairs) :=
  u.all fun e =>
    match pathsOf c u e with
    | [a,b] => a+3 == b
    | _ => false

def twisted (c : Board) (u : Pairs) := u.any fun e => one c (u.erase e)

def target (c : Board) (u : Pairs) :=
  let e := edge 1 3
  u.contains e && match contract c [e] with
    | none => false
    | some d =>
      let v := u.erase e
      let j := joins v
      (root d).length == 12 && atPt j (lo d.t) == 0 && atPt j (lo d.b) == 0 && twisted d v

/-- In the one-cycle six-name graph label 1 designates the
component containing the start of the fourteen moves. In the
seven-name graph the labels are 1 plus the invariant parity. -/
def extra (g : Forest) (u : Pairs) :=
  if g.c.n = 7 then g.col u == 1 + parity g.c (extension g.c u)
  else if lo g.c.b = 11 ∧ g.col u = 1 then
    !(twisted g.c u) && (!clear g.c u || diffThree g.c u)
  else true

/-- Each component contributes three counters (size, twist, free
twist). For seven names the second counter counts target lifts. -/
def tally (g : Forest) (u : Pairs) :=
  let plus := if g.c.n = 7 then (if target g.c u then 65536 else 0)
    else if twisted g.c u then (if clear g.c u then 65536 + 4294967296 else 65536)
    else 0
  (1 + plus) <<< (48*(g.col u - 1))

def merge (x y : Bool × Nat) := (x.1 && y.1, x.2 + y.2)

def check (g : Forest) (u : Pairs) :=
  if extension g.c u = 0 then (g.test u, 0)
  else (g.test u && extra g u, tally g u)

def branch (g : Forest) (e : Nat) :=
  ((candidates g.c.n (g.c.n-5) e).filter fun u => u.all (apart e)).map (e :: ·)

def roll (v : List (Bool × Nat)) := v.foldr merge (true,0)
def part (g : Forest) (e : Nat) := roll ((branch g e).map (check g))
def scan (g : Forest) := roll (((edges g.c.n).filter (fun e => decide (e<256))).map (part g))

def counts (g : Forest) (code : Nat) :=
  (List.range g.roots.length).map fun i =>
    let m := code >>> (48*i)
    (m % 65536, (m >>> 16) % 65536, (m >>> 32) % 65536)

theorem roll_ok {α : Type} {f : α → Bool × Nat} {xs : List α}
    (h : (roll (xs.map f)).1 = true) : ∀ x ∈ xs, (f x).1 = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    change ((f y).1 && (roll (ys.map f)).1) = true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact a
    · exact ih b x hm

theorem scan_ok {g : Forest} (size : 5 ≤ g.c.n) (h : (scan g).1 = true) :
    g.Certified ∧ ∀ u, Vertex g.c u → extra g u = true := by
  have a (u : Pairs) (m : u ∈ candidates g.c.n (g.c.n-4) 256) : (check g u).1 = true := by
    rw [show g.c.n - 4 = (g.c.n-5)+1 by omega,candidates] at m
    obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp m
    exact roll_ok (roll_ok h e he) u hu
  constructor
  · intro u m
    have ok := a u m
    unfold check at ok
    split at ok
    · exact ok
    · exact (Bool.and_eq_true _ _ |>.mp ok).1
  · intro u v
    have ok := a u v.1
    rw [check, ite_eq_right v.2] at ok
    exact (Bool.and_eq_true _ _ |>.mp ok).2

theorem fourteen_targets :
    let c := board 6 6
    let u := [edge 8 10,edge 2 4]
    clear c u = true ∧ twisted c u = true ∧
    pathsOf c u (edge 2 4) = [2,3] ∧ pathsOf c u (edge 8 10) = [6,7] := by
  decide +kernel

end Qwe.PaperExchange
