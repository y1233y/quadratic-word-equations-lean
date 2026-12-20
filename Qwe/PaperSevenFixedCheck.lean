import Qwe.PaperSevenFixed
import Qwe.PaperReconstructIso

/-! Coverage of the seven-name diagram. A row that does not occur on
the one-cycle board is excluded by a proper two-colouring constant on
each matching edge. This check uses neither a determinant nor any
inference about absence of short paths. -/
namespace Qwe.Rauzy.Seven.Fixed
open Diagram Finite Qwe.PaperExchange Qwe.PaperExchange.SevenParity

def pin : Place := place (1,false) (7,false)

def picture (p : Local.Row) : Frame :=
  ⟨none,gaps pin none (state p).1,gaps pin none (state p).2⟩

def color (mask : Nat) : Point → Bool
  | none => mask.testBit 0
  | some (i,b) => mask.testBit (2*i+b.toNat)

def cut (p : Local.Row) (mask : Nat) :=
  let H := picture p
  let k := color mask
  (p.length == 7 && p.head? == some 7) &&
  (H.top ++ H.bottom).all (fun a => k a.1 == k a.2.1) &&
  H.points.any (fun x => k x != k none)

variable {p : Local.Row} {s : State} {u : Pairs} {mask : Nat}

private theorem good_picture (v : Proper (state p)) (len : p.length = 7)
    (head : p.head? = some 7) : Trace.Good (picture p) pin (state p) := by
  have meet : initial pin none (state p).1 = initial pin none (state p).2 := by
    cases p with
    | nil => contradiction
    | cons y ys =>
      have b := Option.some.inj head
      subst y
      change initial pin none ((Local.top (7 :: ys : List Int).length).map Finite.cell) = _
      rw [len]
      rfl
  have nd : (((picture p).top).map Prod.fst).Nodup := by
    change ((gaps pin none ((Local.top p.length).map Finite.cell)).map Prod.fst).Nodup
    rw [len]
    decide +kernel
  have h := shared_support pin none v.1.2 meet
  exact ⟨⟨nd,h.nodup nd,h⟩,⟨meet,.rfl,.rfl⟩,v.1,v.2.1⟩

/-- A normalized display of a connected state cannot have a nontrivial
colouring constant on all the matching edges. -/
theorem excludes (v : Proper s) (one : Marked.cycles s = 1) (rep : Bare s (state p))
    (h : cut p mask = true) : False := by
  simp only [cut,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨len,head⟩,along⟩,y,mem,diff⟩ := h
  have q := good_picture ⟨Bare.valid rep v.1,Bare.distinct rep v.2.1,Bare.irred rep v.2.2⟩ len head
  obtain ⟨r,_,m,d⟩ := Marked.frame_ok v.1 v.2.1
  have a : Trace.Good (Marked.frame s) m s := ⟨r,d,v.1,v.2.1⟩
  obtain ⟨f,iso⟩ := Reconstruct.of_bare a q rep
  have step {x z : Point} (b : Bool) (k : (x,z) ∈ endpoints ((Marked.frame s).row b)) :
      color mask (f x) = color mask (f z) := by
    have w := (iso.edges b).mem_iff.mp (List.mem_map_of_mem k)
    obtain ⟨⟨x',z',g⟩,e,t⟩ := List.mem_map.mp w
    change (x',z') = (f x,f z) at t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    apply along (f x,f z,g)
    cases b
    · exact List.mem_append_left _ e
    · exact List.mem_append_right _ e
  have travel {x z} (c : Marked.Connected (Marked.frame s) x z) :
      color mask (f x) = color mask (f z) := by
    induction c with
    | self => rfl
    | edge h =>
      rcases List.mem_append.mp h with e|e
      · exact step false (List.mem_map_of_mem (f := fun w : Arc => (w.1,w.2.1)) e)
      · exact step true (List.mem_map_of_mem (f := fun w : Arc => (w.1,w.2.1)) e)
    | symm _ ih => exact ih.symm
    | trans _ _ l k => exact l.trans k
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (iso.bij.mem_iff.mpr mem)
  obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp one
  have same (z) (mz : z ∈ (Marked.frame s).points) : Marked.Connected (Marked.frame s) z = c :=
    List.mem_singleton.mp (eq ▸ Marked.classes_mem z mz)
  have root : (Marked.frame s).root ∈ (Marked.frame s).points :=
    (a.aux false).support.mem_iff.mp List.mem_cons_self
  have conn := (Marked.same_class _ _).mp ((same x mx).trans (same _ root).symm)
  exact diff ((travel conn).trans (congrArg (color mask) iso.root))

inductive CoveredList : List Pairs → Prop
  | nil : CoveredList []
  | cons {v vs} : Covered v → CoveredList vs → CoveredList (v::vs)

def verify : List Local.Row → List Nat → List Pairs → Bool
  | [],[],[] => true
  | p::ps,0::ks,u::us => (p == row u) && verify ps ks us
  | p::ps,(n+1)::ks,us => cut p (n+1) && verify ps ks us
  | _,_,_ => false

def Classified (p : Local.Row) :=
  ∀ {s}, Proper s → Marked.cycles s = 1 → Bare s (state p) →
    ∃ u, Covered u ∧ p = row u

private theorem sound {ps ks us} (all : CoveredList us) (check : verify ps ks us = true) :
    ∀ p ∈ ps, Classified p := by
  induction ps generalizing ks us with
  | nil => simp
  | cons p ps ih =>
    have info : Classified p ∧ ∀ q ∈ ps, Classified q := by
      cases ks with
      | nil => cases all <;> contradiction
      | cons k ks =>
        cases k with
        | zero =>
          cases all with
          | nil => contradiction
          | cons a b =>
            rw [verify,Bool.and_eq_true,beq_iff_eq] at check
            exact ⟨fun _ _ _ => ⟨_,a,check.1⟩,ih b check.2⟩
        | succ n =>
          rw [verify,Bool.and_eq_true] at check
          exact ⟨fun v one rep => False.elim (excludes v one rep check.1),ih all check.2⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact info.1
    · exact info.2 q m

def Checked (ls : List (List Nat)) := ∀ p ∈ ls.flatMap Seven.rows, Classified p

theorem checked {ls : List (List Nat)} (ks : List Nat) {us : List Pairs}
    (h : CoveredList us) (test : verify (ls.flatMap Seven.rows) ks us = true) : Checked ls :=
  sound h test

theorem merge {ls ms} (a : Checked ls) (b : Checked ms) : Checked (ls ++ ms) := by
  intro p hp
  rw [List.flatMap_append] at hp
  rcases List.mem_append.mp hp with h|h
  · exact a p h
  · exact b p h

end Qwe.Rauzy.Seven.Fixed
