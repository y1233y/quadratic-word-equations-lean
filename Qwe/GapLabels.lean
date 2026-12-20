import Qwe.RauzyCore
import Qwe.Growth

/-! Distinguish gaps even when their contents are empty, palindromic,
or identical. Recovering the original words commutes with each turn,
including the reversal of a gap. -/
namespace Qwe.Rauzy

abbrev GapMap := Signed.Substitution

variable {s t : State} {a : Act} {as : List Act} {u v w : Row}
  {k : Nat} (F : GapMap)

def fillCell (c : Cell) : Cell := {c with gap := Signed.replaceRow F c.gap}
def fill (s : State) : State := (s.1.map (fillCell F),s.2.map (fillCell F))

theorem fill_bar (g : Signed.Row) :
    Signed.replaceRow F (Signed.bar g) = Signed.bar (Signed.replaceRow F g) := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    rw [show Signed.bar (c::g) = Signed.bar g ++ [(c.1,!c.2)] by simp [Signed.bar],
      Signed.replace_append,ih,Signed.replace_cons F c,Signed.bar_append]
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> simp [Signed.replaceToken,Signed.replaceRow,Signed.bar_bar] <;> rfl

@[simp] theorem names_fill (u : Row) : names (u.map (fillCell F)) = names u := by
  simp [names,List.map_map,Function.comp_def,fillCell]

@[simp] theorem signs_fill (u : Row) : signAt (u.map (fillCell F)) = signAt u := by
  funext i
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.map_cons,signAt_cons,ih,fillCell]

@[simp] theorem event_fill (s : State) (b : Bool) : event (fill F s) b = event s b := by
  cases b <;> simp [event,fill]

@[simp] theorem distinct_fill (s : State) : Distinct (fill F s) ↔ Distinct s := by
  simp [Distinct,Negative.Distinct,forget,strip,fill]

@[simp] theorem irred_fill (s : State) : Irred (fill F s) ↔ Irred s := by
  simp [Irred,fill]

theorem Win.fill (h : Win u v w) :
    Win (u.map (fillCell F)) (v.map (fillCell F)) (w.map (fillCell F)) := by
  cases h with
  | pos n =>
    simp only [List.map_cons,List.map_append,fillCell]
    exact .pos n
  | neg n =>
    simp only [List.map_cons,List.map_append,fillCell,fill_bar]
    exact .neg n

theorem Turn.fill {b : Bool} (h : Turn s b t) : Turn (Rauzy.fill F s) b (Rauzy.fill F t) := by
  cases h with
  | top w ok => exact .top (w.fill F) ((distinct_fill F _).mpr ok)
  | bottom w ok => exact .bottom (w.fill F) ((distinct_fill F _).mpr ok)

theorem Path.fill (p : Path s as t) : Path (Rauzy.fill F s) as (Rauzy.fill F t) := by
  induction p with
  | nil => exact .nil _
  | cons m _ ih => exact .cons ⟨m.1.fill F,by rw [event_fill,m.2]⟩ ih

theorem Cost.fill (h : Cost k s t) : Cost k (Rauzy.fill F s) (Rauzy.fill F t) := by
  obtain ⟨_,_,p,⟨f,d,i,j,rfl⟩,le⟩ := h
  exact ⟨_,_,p.fill F,⟨f,d,i,j,by
    simp [rename,Rauzy.fill,List.map_map,Function.comp_def,paint,fillCell]⟩,le⟩

theorem unfill_win (h : Win (u.map (fillCell F)) (v.map (fillCell F)) w) :
    ∃ z, Win u v z ∧ z.map (fillCell F) = w := by
  generalize hu : u.map (fillCell F) = r at h
  generalize hv : v.map (fillCell F) = q at h
  cases h with
  | pos n =>
    obtain ⟨x,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hu
    obtain ⟨y,t,rfl,rfl,e⟩ := List.map_eq_cons_iff.mp hv
    obtain ⟨p,q,rfl,rfl,f⟩ := List.map_eq_append_iff.mp e
    obtain ⟨⟨i,b,g⟩,z,rfl,eq,rfl⟩ := List.map_eq_cons_iff.mp f
    simp only [fillCell,Cell.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨_,Win.pos n,by simp [fillCell]⟩
  | neg n =>
    obtain ⟨x,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hu
    obtain ⟨y,t,rfl,rfl,e⟩ := List.map_eq_cons_iff.mp hv
    obtain ⟨p,q,rfl,rfl,f⟩ := List.map_eq_append_iff.mp e
    obtain ⟨⟨i,b,g⟩,z,rfl,eq,rfl⟩ := List.map_eq_cons_iff.mp f
    simp only [fillCell,Cell.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨_,Win.neg n,by simp [fillCell,fill_bar]⟩

theorem unfill_turn {b : Bool} (h : Turn (fill F s) b t) :
    ∃ z, Turn s b z ∧ fill F z = t := by
  generalize hs : fill F s = r at h
  cases h with
  | top h ok =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    obtain ⟨z,m,rfl⟩ := unfill_win F h
    exact ⟨_,.top m ((distinct_fill F (s.1,z)).mp ok),rfl⟩
  | bottom h ok =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    obtain ⟨z,m,rfl⟩ := unfill_win F h
    exact ⟨_,.bottom m ((distinct_fill F (z,s.2)).mp ok),rfl⟩

theorem unfill_path (p : Path (fill F s) as t) :
    ∃ z, Path s as z ∧ fill F z = t := by
  generalize hs : fill F s = r at p
  induction p generalizing s with
  | nil => exact ⟨_,.nil _,hs⟩
  | @cons r t u a as m _ ih =>
    subst r
    obtain ⟨z,h,e⟩ := unfill_turn F m.1
    obtain ⟨w,q,d⟩ := ih e
    exact ⟨w,.cons ⟨h,m.2.trans (event_fill F s a.1)⟩ q,d⟩

def label (b : Bool) (x : Nat) := 2 * x + b.toNat
def labelCell (b : Bool) (c : Cell) : Cell :=
  {c with gap := [(.var (label b c.name),false)]}

def tagged (s : State) : State :=
  (s.1.map (labelCell false),s.2.map (labelCell true))

@[simp] theorem names_label (b : Bool) (u : Row) :
    names (u.map (labelCell b)) = names u := by
  simp [names,List.map_map,Function.comp_def,labelCell]

def gapAt (i : Nat) : Row → Signed.Row
  | [] => []
  | c :: cs => if c.name = i then c.gap else gapAt i cs

theorem gapAt_mem {c : Cell} (nd : (names u).Nodup) (mem : c ∈ u) :
    gapAt c.name u = c.gap := by
  induction u with
  | nil => cases mem
  | cons d u ih =>
    rcases List.mem_cons.mp mem with eq | h
    · subst c; simp [gapAt]
    · obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      have ne : d.name ≠ c.name := fun e => n (List.mem_map.mpr ⟨c,h,e.symm⟩)
      rw [gapAt,ite_eq_right ne,ih t h]

def contents (s : State) : GapMap :=
  fun i => gapAt (i / 2) (if i % 2 = 1 then s.2 else s.1)

theorem label_recover {b : Bool} (e : u = if b then s.2 else s.1) (nd : (names u).Nodup) :
    (u.map (labelCell b)).map (fillCell (contents s)) = u := by
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id (l := u))
  apply List.map_congr_left
  intro c h
  have one : contents s (label b c.name) = c.gap := by
    rw [contents,show label b c.name / 2 = c.name by unfold label; cases b <;> simp <;> omega,
      show (if label b c.name % 2 = 1 then s.2 else s.1) = u by
        rw [e]; cases b <;> simp [label,Nat.add_mod]]
    exact gapAt_mem nd h
  simp [fillCell,labelCell,Signed.replaceRow,Signed.replaceToken,one]

theorem fill_tagged (v : Valid s) : fill (contents s) (tagged s) = s := by
  exact Prod.ext (label_recover rfl v.1) (label_recover rfl (v.2.nodup v.1))

def Labelled11 (C : Nat) :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t →
    Path (tagged s) as t → Cost (C * s.1.length^12) (tagged s) t

theorem labelled_iff {C : Nat} : Labelled11 C ↔ Proposition11 C := by
  constructor
  · intro hyp s t as v d it p
    have eq := fill_tagged v
    have p' : Path (fill (contents s) (tagged s)) as t := by rwa [eq]
    obtain ⟨w,q,rfl⟩ := unfill_path (contents s) p'
    have r := (hyp v d ((irred_fill _ _).mp it) q).fill (contents s)
    rwa [eq] at r
  · intro hyp s t as v d it p
    have ok : Valid (tagged s) := by simpa [Valid,tagged] using v
    have ds : Distinct (tagged s) := by
      apply (distinct_fill (contents s) _).mp
      rwa [fill_tagged v]
    simpa [tagged] using hyp ok ds it p
end Qwe.Rauzy
