import Qwe.PaperEntryData
import Qwe.PaperDiagramCount

/-! §§8.4 and 10.3. Read each excluded six-name row as a matching
diagram. Its list of marks specifies a two-colouring: change colour
at a marked name on the top row and keep it across every gap. Check
both rows directly, including the identification of the two heads. -/
namespace Qwe.Rauzy.PaperEntry
open Diagram Finite Promote
variable {p : Local.Row} {s : State}

private def pin : Place := place (1,false) (6,false)

private def picture (p : Local.Row) : Frame :=
  ⟨none,gaps pin none (state p).1,gaps pin none (state p).2⟩

private def color (marks : List Nat) : Point → Bool
  | none => false
  | some (i,b) => marks.contains 6 !=
    ((marks.countP fun k => decide (k < i + b.toNat)) % 2 == 1)

def cut (p : Local.Row) (marks : List Nat) :=
  let H := picture p
  let k := color marks
  (p.length == 6 && p.head? == some 6) &&
  (H.top ++ H.bottom).all (fun a => k a.1 == k a.2.1) &&
  H.points.any (fun x => k x != k none)

def Split (p : Local.Row) := ∃ marks, cut p marks = true

private theorem good_picture (v : Proper (state p)) (len : p.length = 6)
    (head : p.head? = some 6) : Trace.Good (picture p) pin (state p) := by
  have meet : initial pin none (state p).1 = initial pin none (state p).2 := by
    cases p with
    | nil => contradiction
    | cons y ys =>
      have b := Option.some.inj head
      subst y
      change initial pin none ((Local.top (6 :: ys : List Int).length).map Finite.cell) = _
      rw [len]
      rfl
  have nd : (((picture p).top).map Prod.fst).Nodup := by
    change ((gaps pin none ((Local.top p.length).map Finite.cell)).map Prod.fst).Nodup
    rw [len]
    decide +kernel
  have h := shared_support pin none v.1.2 meet
  exact ⟨⟨nd,h.nodup nd,h⟩,⟨meet,.rfl,.rfl⟩,v.1,v.2.1⟩

theorem Split.excludes (h : Split p) (v : Proper s) (rep : Bare s (state p)) :
    Marked.cycles s ≠ 1 := by
  obtain ⟨marks,h⟩ := h
  simp only [cut,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨len,head⟩,along⟩,y,mem,diff⟩ := h
  have w : Proper (state p) := ⟨Bare.valid rep v.1,Bare.distinct rep v.2.1,Bare.irred rep v.2.2⟩
  have q := good_picture w len head
  intro one
  rw [Seven.bare_cycles v w rep,Seven.count_classes w q.dis q.reg] at one
  obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp one
  have same (z) (mz : z ∈ (picture p).points) : Marked.Connected (picture p) z = c :=
    List.mem_singleton.mp (eq ▸ Marked.classes_mem z mz)
  have root : (picture p).root ∈ (picture p).points :=
    (q.aux false).support.mem_iff.mp List.mem_cons_self
  have travel {x z} (c : Marked.Connected (picture p) x z) :
      color marks x = color marks z := by
    induction c with
    | self => rfl
    | edge h => exact along _ h
    | symm _ ih => exact ih.symm
    | trans _ _ l k => exact l.trans k
  exact diff (travel ((Marked.same_class _ _).mp ((same y mem).trans (same _ root).symm)))

def guard (p : Local.Row) : Route → Bool
  | .blocked marks => cut p marks
  | _ => true

def guards : List Local.Row → List Route → Bool
  | [],[] => true
  | p::ps,r::rs => guard p r && guards ps rs
  | _,_ => false

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem guarded : guards Check.sixRows sixRoutes = true := by
  rw [entryRows_eq]
  decide +kernel

theorem guarded_row {ps : List Local.Row} {rs : List Route} (m : p ∈ ps)
    (ok : table true ps rs = true) (g : guards ps rs = true) :
    ∃ r, test true p r = true ∧ guard p r = true := by
  induction ps generalizing rs with
  | nil => contradiction
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ok
      obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp g
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨r,a,c⟩
      · exact ih m b d

end Qwe.Rauzy.PaperEntry
