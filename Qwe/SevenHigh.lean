import Qwe.PaperCycleBound
import Qwe.SevenVisit
import Qwe.InvCapacity

/-! A full principal submatrix on k retained names forces μ ≥ k−1.
Encode any coloring of the alternating cycles by the common starting
color and the jumps at all names outside that submatrix. -/
namespace Qwe.Rauzy.Inversion
open Diagram Marked

private theorem inject_count {α β : Type} {u : List α} {v : List β} (nd : u.Nodup)
    (encode : (α → Bool) → β → Bool)
    (inj : ∀ f g, (∀ j ∈ v, encode f j = encode g j) → ∀ i ∈ u, f i = g i) :
    u.length ≤ v.length := by
  classical
  let read (y : β → Bool) (i : α) :=
    decide (∃ f, (∀ j ∈ v, encode f j = y j) ∧ f i = true)
  apply capacity nd read
  · intro y w eq i _
    apply Bool.eq_iff_iff.mpr
    simp only [read,decide_eq_true_eq]
    constructor
    · rintro ⟨f,h,b⟩
      exact ⟨f,fun j hj => (h j hj).trans (eq j hj),b⟩
    · rintro ⟨f,h,b⟩
      exact ⟨f,fun j hj => (h j hj).trans (eq j hj).symm,b⟩
  · intro f
    refine ⟨encode f,?_⟩
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [read,decide_eq_true_eq]
    constructor
    · rintro ⟨g,h,b⟩
      exact (inj g f h i hi).symm.trans b
    · exact fun b => ⟨f,fun _ _ => rfl,b⟩

private theorem unique_classes (F : Frame) : (classes F).Nodup := by
  classical
  unfold classes
  generalize F.points.map (Connected F) = l
  induction n : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => exact .nil
    | cons c l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ ?_ _ rfl⟩
      · intro mem
        have e := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
        simp at e
      · have le := List.length_filter_le (fun b => !(b == c)) l
        simp at n
        omega

variable {s : State} {F : Frame} {m : Place} {p q : List Nat}

private theorem vanished {x : Bits} (full : Full (mat s) p)
    (part : (p ++ q).Perm (names s.1)) (k : Kernel (mat s) (names s.1) x)
    (off : ∀ i ∈ q, x i = false) : ∀ i ∈ names s.1, x i = false := by
  have small : Kernel (mat s) p x := by
    intro i hi
    have h := k i (part.mem_iff.mp (List.mem_append_left _ hi))
    have zero : dot (mat s) q x i = false :=
      Chords.parity_zero (by intro j hj; simp [off _ hj])
    rw [dot,←Chords.parity_perm part,Chords.parity_append] at h
    change (dot (mat s) p x i ^^ dot (mat s) q x i) = false at h
    simpa [zero] using h
  intro i hi
  exact (List.mem_append.mp (part.mem_iff.mpr hi)).elim (full x small i) (off i)

private def colorAt (F : Frame) (f : (Point → Prop) → Bool) : Color :=
  fun p => f (Connected F p)

private def record (s : State) (F : Frame) (m : Place)
    (f : (Point → Prop) → Bool) : Option Nat → Bool
  | none => colorAt F f (initial m F.root s.1)
  | some i => jump m (colorAt F f) i

private theorem recover (d : Displays F m s) (v : Valid s)
    (full : Full (mat s) p) (part : (p ++ q).Perm (names s.1))
    (f g : (Point → Prop) → Bool)
    (same : ∀ i ∈ none :: q.map some, record s F m f i = record s F m g i) :
    ∀ x ∈ classes F, f x = g x := by
  classical
  let c : Color := fun x => colorAt F f x ^^ colorAt F g x
  have equal {x y : Point} (e : Connected F x y) : c x = c y := by
    simp only [c,colorAt,(same_class _ _).mpr e]
  have top : EqualGaps c F.top := by
    rintro ⟨x,y,h⟩ mem
    exact equal (.edge (List.mem_append_left _ mem))
  have bot : EqualGaps c F.bottom := by
    rintro ⟨x,y,h⟩ mem
    exact equal (.edge (List.mem_append_right _ mem))
  have off : ∀ i ∈ q, jump m c i = false := by
    intro i hi
    have e := same (some i) (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
    simp only [record,jump] at e
    have swap : ∀ a b u w : Bool, (a ^^ b) = (u ^^ w) → ((a ^^ u) ^^ (b ^^ w)) = false := by
      decide
    exact swap _ _ _ _ e
  have zero := vanished full part (EqualGaps.kernel d v top bot) off
  have init : c (initial m F.root s.1) = false := by
    have e := same none List.mem_cons_self
    simp only [record] at e
    simp [c,e]
  have row : EqualGaps c (gaps m F.root s.1) := fun _ e => top _ (d.top.mem_iff.mp e)
  have read := row.read v.1 init
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hx)
  have no : c y = false := by
    rcases point_cases d hy with rfl|⟨i,hi,b,rfl⟩
    · rw [read.stop,Chords.parity_zero zero]; rfl
    · have sum : Chords.parity (names s.1)
          (fun j => prior (names s.1) i j && jump m c j) = false :=
        Chords.parity_zero (by intro j hj; simp [zero _ hj])
      rw [read.pin _ hi b,tone,sum,zero _ hi]
      simp
  simpa [c,colorAt] using no

/-- The dimension estimate from a full principal subset. No condition
on the arrangement of the remaining names is required. -/
theorem full_mu (v : Proper s) (full : Full (mat s) p) (nd : p.Nodup)
    (sub : p ⊆ names s.1) : p.length ≤ Marked.mu s + 1 := by
  let keep := fun i => decide (i ∈ p)
  let q := (names s.1).filter (fun i => !keep i)
  have chosen : p.Perm ((names s.1).filter keep) := by
    apply (List.perm_ext_iff_of_nodup nd (List.Pairwise.filter _ v.1.1)).mpr
    intro i
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  have part : (p ++ q).Perm (names s.1) :=
    (chosen.append_right _).trans (List.filter_append_perm _ _)
  obtain ⟨_,_,m,d⟩ := frame_ok v.1 v.2.1
  have cap := inject_count (unique_classes (frame s)) (record s (frame s) m)
    (recover d v.1 full part)
  rw [List.length_cons,List.length_map] at cap
  change cycles s ≤ q.length + 1 at cap
  have len : p.length + q.length = s.1.length := by
    simpa [names] using part.length_eq
  rw [mu_eq v.1 v.2.1]
  omega

end Qwe.Rauzy.Inversion

namespace Qwe.Rauzy.Seven
open Inversion

theorem opened_high {s : State} (v : Proper s) (o : Opened s) : 6 ≤ Marked.mu s := by
  obtain ⟨w,d,⟨vw,len,one,_⟩,_,_,_,rfl⟩ := o
  have le := Deletion.expand_mono vw v
  rw [Marked.mu_eq vw.1 vw.2.1,len,one] at le
  exact le

theorem marked_high {s : State} (v : Proper s) (h : Marked.seven s) : 6 ≤ Marked.mu s := by
  obtain ⟨t,_,_,p,_,vt,o,_⟩ := visit v h
  rw [Marked.invariant (.edge v vt (Cost.of_path p))]
  exact opened_high vt o

end Qwe.Rauzy.Seven
