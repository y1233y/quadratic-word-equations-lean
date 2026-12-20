import Qwe.FreshLetters
import Qwe.MakeCuts
import Qwe.Lines
import Qwe.Compress
import Qwe.Growth

/-! §4.3. Give every slot its oriented word along the corresponding
cut path. Restore the actual position indices in each reading. -/
namespace Qwe.Dual

abbrev PathWord := Strand CTag Link
def dropIndices (u : List (Link × Bool)) : List Signed.Letter := u.map (Prod.map Prod.fst id)
def assign (w : Spell) : Signed.Assignment := fun x => dropIndices (w x)
def traceSlot (b : Bool) (w : Spell) (s : Slot) : List (Link × Bool) :=
  let v := moveLetters b (phrase w s.1)
  if s.2 then revWord v else v

def traceLine (g : Val) (b : Bool) (w : Spell) : Line → List (Link × Bool)
  | .last s => traceSlot b w s
  | .step s (x,d) t => traceSlot b w s ++ (explicit g b x,d) :: traceLine g b w t

def traceReading (g : Val) (b : Bool) (w : Spell) (a : Reading) : PathWord :=
  ⟨a.l,traceLine g b w a.line,a.r⟩

theorem drop_rev (v : List (Link × Bool)) :
    dropIndices (revWord v) = revWord (dropIndices v) := by
  simp [dropIndices,revWord,List.map_reverse,Function.comp_def,Prod.map]

private theorem realize_slot (b : Bool) (w : Spell) (s : Slot) :
    Signed.expand (assign w) (slotRow s) = dropIndices (traceSlot b w s) := by
  have eq (u : List (Link × Bool)) : dropIndices (moveLetters b u) = dropIndices u := by
    simp [dropIndices,moveLetters,Prod.map,Function.comp_def,push]
  rcases s with ⟨_ | i,d⟩
  · cases d <;> rfl
  · cases d <;> simp [slotRow,traceSlot,phrase,drop_rev,eq,Signed.read,assign]
    <;> rfl

theorem realize_line (g : Val) (b : Bool) (w : Spell) (t : Line) :
    Signed.expand (assign w) (encode t) = dropIndices (traceLine g b w t) := by
  induction t with
  | last s => exact realize_slot b w s
  | step s x t ih =>
    rcases x with ⟨x,d⟩
    rw [encode,traceLine,Signed.expand_append,Signed.expand_cons,realize_slot,ih]
    simp [dropIndices,explicit,Signed.read]
    cases d <;> rfl


private theorem same_slot (g : Val) (b : Bool) (w : Spell) (s : Slot) (x y : Occ) :
    Same (adj (outer g b x) (traceSlot b w s) (outer g b y)) (inflate g b w (face s x y)) := by
  rcases s with ⟨i,d⟩
  cases d with
  | false => exact Same.refl _
  | true =>
    change Same (adj _ (revWord (moveLetters b (phrase w i))) _)
      (adj (outer g b y) (moveLetters b (phrase w i)) (outer g b x))
    rw [adj_rev]
    exact (Same.swap_all _).trans (.of_perm (List.reverse_perm _))

theorem same_line (g : Val) (b : Bool) (w : Spell) (x y : Occ) (t : Line) :
    Same (adj (outer g b x) (traceLine g b w t) (outer g b y))
      ((faces x y t).flatMap (inflate g b w)) := by
  induction t generalizing x with
  | last s =>
    rw [faces,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact same_slot g b w s x y
  | step s a t ih =>
    rcases a with ⟨i,d⟩
    rw [traceLine,adj_join,faces,List.flatMap_cons]
    exact (same_slot g b w s x (.inr (i,d))).append (ih (.inr (i,!d)))

theorem same_rows (g : Val) (b : Bool) (w : Spell) (ps : List Reading) :
    Same ((ps.map (traceReading g b w)).flatMap edges)
      ((ps.flatMap Reading.faces).flatMap (inflate g b w)) := by
  induction ps with
  | nil => exact Same.refl _
  | cons a ps ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_append]
    exact (same_line g b w (.inl a.l) (.inl a.r) a.line).append ih


private theorem along {x y : LP} {w : List (Link × Bool)} {a : LP → Nat}
    (edge : ∀ i b, a (.inr (i,b)) = a (.inr (i,!b)))
    (ok : ∀ e ∈ adj x w y, a e.1 = a e.2) : a x = a y := by
  induction w generalizing x with
  | nil => exact ok (x,y) (List.mem_cons_self ..)
  | cons p w ih =>
    rcases p with ⟨i,d⟩
    have h : a x = a (.inr (i,d)) := ok _ (List.mem_cons_self ..)
    exact h.trans ((edge i d).trans
      (ih (x := .inr (i,!d)) (fun e m => ok _ (List.mem_cons_of_mem _ m))))

variable {g : Val} {r : Rows} {cs : List CTag} {xs : List Nat} {bs : Selections}
  {w : Spell}

def records (g : Val) (b : Bool) (w : Spell) (as : List Reading) :=
  (as.map (traceReading g b w)).flatMap edges

structure Readout (g : Val) (b : Bool) (w : Spell) (r : Rows) (cs : List CTag)
    (xs : List Nat) (bs : Selections) (as : List Reading) (letter : CTag → Nat) : Prop where
  faces : (as.flatMap Reading.faces).Perm (surround b r bs)
  ends : (as.flatMap Reading.ends).Perm cs
  names : (as.flatMap Reading.names).Perm xs
  matchesEdges : Same (records g b w as) (matchRows (lr g) r)
  colors : ∀ a ∈ as, letter a.l = letter a.r


theorem read_side (ok : soundRows g r) (mk : (marks r).Perm (collection cs xs)) (nx : xs.Nodup)
    (root : Rooted (matchRows (lr g) r))
    {lab : LP → Nat} {dec : Nat → Nat} (fresh : Fresh.Labels (matchRows (lr g) r) g lab dec)
    (parts : Decomposition g r xs bs w) (b : Bool) :
    ∃ as, Readout g b w r cs xs bs as (fun c => lab (.inl c)) := by
  have inc := (occupied b (fun e m => ⟨(ok e m).1,(ok e m).2.1⟩) parts.exactJ).trans mk
  have good := compress_root_of_internals (parts.labels b) (dots_nd xs _ nx)
    (transfer_root root (parts.parts b))
  obtain ⟨as,f,e,n⟩ := lines _ _ _ inc good nx
  have agree : Same (records g b w as) (matchRows (lr g) r) :=
    (same_rows g b w as).trans ((Same.of_perm (f.flatMap_right _)).trans (parts.parts b))
  refine ⟨as,f,e,n,agree,?_⟩
  intro a m
  apply along fresh.along_edge (x := .inl a.l) (y := .inl a.r) (w := traceLine g b w a.line)
  rintro ⟨u,v⟩ mem
  have mm : (u,v) ∈ records g b w as :=
    List.mem_flatMap.mpr ⟨traceReading g b w a,List.mem_map_of_mem m,mem⟩
  rcases agree.mem mm with h | h
  · exact fresh.at_vertex _ h
  · exact (fresh.at_vertex _ h).symm

end Qwe.Dual
