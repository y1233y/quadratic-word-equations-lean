import Qwe.RauzyCore

/-! Execute a prescribed list of winning rows while retaining all directed gap labels. -/
namespace Qwe.Rauzy.Near.Replay
variable {x y : Cell} {u v w : Row} {s t : State} {b : Bool} {bs : List Bool}

def cut (x y : Cell) (v : Row) : Option Row :=
  let k := (names v).idxOf x.name
  let p := v.take k
  match v.drop k with
  | [] => none
  | z::q =>
    if z.name = x.name ∧ x.name ≠ y.name then
      if z.sign = x.sign then some (p ++ y::z::q)
      else some (p ++ ⟨x.name,!x.sign,Signed.bar y.gap⟩ :: ⟨y.name,!y.sign,z.gap⟩ :: q)
    else none

theorem win (h : cut x y v = some w) (u : Row) : Win (x::u) (y::v) w := by
  unfold cut at h
  dsimp only at h
  split at h
  · contradiction
  next z q e =>
    split at h
    next info =>
      have eq := List.take_append_drop ((names v).idxOf x.name) v
      rw [e] at eq
      generalize v.take ((names v).idxOf x.name) = p at eq h
      rw [←eq]
      split at h
      next sign =>
        obtain rfl := Option.some.inj h
        have ez : z = ⟨x.name,x.sign,z.gap⟩ := by rw [←info.1,←sign]
        rw [ez]
        exact Win.pos info.2
      next sign =>
        obtain rfl := Option.some.inj h
        have opp : z.sign = !x.sign := by cases a : z.sign <;> cases b : x.sign <;> simp_all
        have ez : z = ⟨x.name,!x.sign,z.gap⟩ := by rw [←info.1,←opp]
        rw [ez]
        exact Win.neg info.2
    next => contradiction

def top : State → Option State
  | (x::u,y::v) =>
    match cut x y v with
    | some (z::w) => if x.name = z.name then none else some (x::u,z::w)
    | _ => none
  | _ => none

theorem top_ok (h : top s = some t) : Turn s false t := by
  unfold top at h
  split at h
  next x u y v =>
    split at h
    next z w e =>
      split at h
      next => contradiction
      next ne =>
        obtain rfl := Option.some.inj h
        exact .top (win e u) ⟨_,_,_,_,rfl,rfl,ne⟩
    next => contradiction
  next => contradiction

def step (s : State) (b : Bool) := if b then (top s.swap).map Prod.swap else top s

theorem legal (h : step s b = some t) : Move s (b,event s b) t := by
  cases b
  · exact ⟨top_ok h,rfl⟩
  obtain ⟨q,hit,eq⟩ := Option.map_eq_some_iff.mp h
  subst t
  have flip {u : State} (h : Distinct u) : Distinct u.swap := by
    obtain ⟨i,j,p,q,h,g,d⟩ := h
    exact ⟨j,i,q,p,g,h,d.symm⟩
  have mirror {r z : State} (h : Turn r false z) : Turn r.swap true z.swap := by
    cases h with
    | top w ok => exact .bottom w (flip ok)
  exact ⟨mirror (top_ok hit),rfl⟩

def play (s : State) : List Bool → Option State
  | [] => some s
  | b::bs => (step s b).bind (fun t => play t bs)

theorem path (h : play s bs = some t) : ∃ as, Path s as t ∧ as.length = bs.length := by
  induction bs generalizing s with
  | nil => obtain rfl := Option.some.inj h; exact ⟨_,.nil _,rfl⟩
  | cons b bs ih =>
    rw [play,Option.bind_eq_some_iff] at h
    obtain ⟨q,e,h⟩ := h
    obtain ⟨as,p,len⟩ := ih h
    exact ⟨_,.cons (legal e) p,by simp [len]⟩

end Qwe.Rauzy.Near.Replay
