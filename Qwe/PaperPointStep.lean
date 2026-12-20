import Qwe.PaperNibbles
import Qwe.MatchingBlocked
import Qwe.RootAux

/-! General correspondence between the packed point moves in Appendix
A.1 and both ordinary signed-row moves in §6.1. Numbering is fixed
for the whole path. Unused fields in the packing are immaterial. -/
namespace Qwe.Rauzy.Diagram.Numbered
open Trace Qwe.PaperExchange Qwe.PaperExchange.Fields

structure Labeling (F : Frame) (e : Point → Nat) : Prop where
  root : e F.root = 0
  fits : ∀ x ∈ F.points, e x < 16
  inj : ∀ x ∈ F.points, ∀ y ∈ F.points, e x = e y → x = y

structure Coordinates (F : Frame) (e : Point → Nat) (m : Place) (s : State) (b : Bool)
    (w : Nat) : Prop where
  head : lo w = e (tip F m s (!b))
  mates : ∀ x ∈ F.points, atPt (hi w) (e x) = e (A F m s b x)

def Fits (F : Frame) (e : Point → Nat) (c : Board) :=
  ∀ b x, x ∈ F.points → atPt (if b then c.b else c.t) (e x) = e (G F b x)

variable {F : Frame} {m n : Place} {s t : State} {b : Bool} {e : Point → Nat}
  {w : Nat} {x y : Point} {c : Board}

theorem root_mem (d : Good F m s) : F.root ∈ F.points :=
  (d.aux false).support.mem_iff.mp
    (List.mem_map_of_mem (f := Prod.fst)
      (show (F.root,tip F m s false) ∈ auxiliary m F.root (side s false) from List.mem_cons_self))

theorem unown (d : Good F m s) (b : Bool) : A F m s b (tip F m s b) = F.root := by
  have q := (d.aux_closed b (root_mem d)).2.2
  rw [d.own] at q
  exact q

theorem unother (d : Good F m s) (b : Bool) : A F m s b (tip F m s (!b)) = origin F m s := by
  have q := (d.aux_closed b d.origin_mem).2.2
  rw [d.other] at q
  exact q

theorem tips (d : Good F m s) (b : Bool) : tip F m s (!b) ≠ tip F m s b := by
  intro h
  apply d.orig_ne
  rw [← unother d b,h,unown d b]

theorem Labeling.nz (r : Labeling F e) (d : Good F m s) (hx : x ∈ F.points)
    (h : x ≠ F.root) : e x ≠ 0 :=
  fun k => h (r.inj _ hx _ (root_mem d) (k.trans r.root.symm))

theorem Coordinates.ne (p : Coordinates F e m s b w) (r : Labeling F e) (d : Good F m s) :
    w ≠ 0 := by
  rintro rfl
  exact r.nz d (d.tip_mem _) (d.tip_ne _) p.head.symm

theorem Coordinates.swap (p : Coordinates F e m s b w) (r : Labeling F e) (d : Good F m s) :
    Coordinates F e m s (!b) (PaperExchange.swap w) := by
  let a := tip F m s (!b)
  let v := tip F m s b
  let h := origin F m s
  have ma : a ∈ F.points := d.tip_mem _
  have mv : v ∈ F.points := d.tip_mem _
  have mh : h ∈ F.points := d.origin_mem
  have z : atPt (hi w) 0 = e v := by
    rw [←r.root,p.mates _ (root_mem d),d.own]
  have az := r.nz d ma (d.tip_ne _)
  have vz := r.nz d mv (d.tip_ne _)
  have hz := r.nz d mh d.orig_ne
  have av : e a ≠ e v := fun k => tips d b (r.inj _ ma _ mv k)
  have ah : e a ≠ e h := fun k => d.tip_ne_origin _ (r.inj _ ma _ mh k)
  have vh : e v ≠ e h := fun k => d.tip_ne_origin _ (r.inj _ mv _ mh k)
  have va : atPt (hi w) (e a) = e h := (p.mates _ ma).trans (congrArg e (unother d b))
  have vv : atPt (hi w) (e v) = 0 :=
    (p.mates _ mv).trans ((congrArg e (unown d b)).trans r.root)
  have hh : atPt (hi w) (e h) = e a := (p.mates _ mh).trans (congrArg e (d.other b))
  have eq : PaperExchange.swap w = 16*switch (hi w) (e a) (e v) (e h) + e v := by
    dsimp only [PaperExchange.swap]
    rw [←at_zero (hi w),z,p.head,show atPt (hi w) (e (tip F m s (!b))) = e h from va]
    rfl
  rw [eq]
  constructor
  · rw [low _ (r.fits _ mv),Bool.not_not]
  intro x hx
  rw [high _ (r.fits _ mv),switch_spec (r.fits _ ma) (r.fits _ mv) (r.fits _ mh)
    az vz hz av ah vh z va vv hh]
  split
  · rename_i k
    rw [r.inj _ hx _ (root_mem d) (k.trans r.root.symm),d.own]
  rename_i k0
  split
  · rename_i k
    rw [r.inj _ hx _ ma k,show a = tip F m s (!b) from rfl,unown d,r.root]
  rename_i ka
  split
  · rename_i k
    have uv := unother d (!b)
    rw [Bool.not_not] at uv
    rw [r.inj _ hx _ mv k,show v = tip F m s b from rfl,uv]
  rename_i kv
  split
  · rename_i k
    rw [r.inj _ hx _ mh k,show h = origin F m s from rfl,d.other,Bool.not_not]
  rename_i kh
  have diff : ∀ j, x ≠ tip F m s j := by
    intro j t
    have : j = b ∨ j = !b := by cases j <;> cases b <;> decide
    rcases this with rfl|rfl
    · exact kv (congrArg e t)
    · exact ka (congrArg e t)
  rw [d.agree b hx (fun j => k0 ((congrArg e j).trans r.root))
    (fun j => kh (congrArg e j)) diff,p.mates _ hx]


/-- The two possible winning rows, including obstructions. -/
def dest (F : Frame) (m : Place) (s : State) (b : Bool) : Point :=
  A F m s b (G F (!b) (tip F m s (!b)))

private theorem tentative {u v : Row} (p : Valid (u,v)) (h : Distinct (u,v)) :
    ∃ v', Win u v v' := by
  obtain ⟨x,y,i,j,hx,hy,diff⟩ := opposed h false
  change u = x :: i at hx
  change v = y :: j at hy
  subst u v
  have hm : x.name ∈ names (y::j) := p.2.mem_iff.mp List.mem_cons_self
  obtain ⟨⟨a,z,g⟩,mem,eq⟩ := List.mem_map.mp ((List.mem_cons.mp hm).resolve_left diff)
  change a = x.name at eq
  subst a
  obtain ⟨r,t,rfl⟩ := List.append_of_mem mem
  by_cases flag : z = x.sign
  · subst z; exact ⟨_,Win.pos diff⟩
  have : z = !x.sign := by cases z <;> cases e : x.sign <;> simp_all
  subst z
  exact ⟨_,Win.neg diff⟩

private theorem flip_distinct {x : State} (h : Distinct x) : Distinct x.swap := by
  obtain ⟨i,j,p,q,a,b,k⟩ := h
  exact ⟨j,i,q,p,b,a,k.symm⟩

theorem can_turn (d : Good F m s) (ok : dest F m s b ≠ F.root) :
    ∃ t, Turn s b t := by
  rcases s with ⟨u,v⟩
  cases b
  · obtain ⟨l,win⟩ := tentative d.v d.d
    have ds : Distinct (u,l) := Classical.byContradiction
      fun h => ok ((blocked d.dis d.reg d.v win).mpr h)
    exact ⟨_,.top win ds⟩
  · have p : Valid (v,u) := ⟨d.v.2.nodup d.v.1,d.v.2.symm⟩
    have r : Regular F.swap := ⟨d.reg.bottom,d.reg.top,d.reg.shared.symm⟩
    obtain ⟨l,win⟩ := tentative p (flip_distinct d.d)
    have ds : Distinct (v,l) := Classical.byContradiction
      fun h => ok ((blocked d.dis.swap r p win).mpr h)
    exact ⟨_,.bottom win (flip_distinct ds)⟩

private def raw (c : Board) (b : Bool) (w : Nat) :=
  slide (if b then c.t else c.b) w

theorem raw_value (d : Good F m s) (p : Coordinates F e m s b w)
    (fit : Fits F e c) :
    raw c b w = if e (dest F m s b) = 0 then 0 else 16 * hi w + e (dest F m s b) := by
  have h := fit (!b) _ (d.tip_mem (!b))
  rw [show (if !b then c.b else c.t) = (if b then c.t else c.b) by cases b <;> rfl] at h
  simp only [raw,slide,p.head,h,p.mates _ (d.gap_closed (!b) (d.tip_mem (!b))).1,dest]
  rfl

private theorem raw_step (r : Labeling F e) (fit : Fits F e c)
    (d : Good F m s) (p : Coordinates F e m s b w) (q : Turn s b t) :
    ∃ n, Good F n t ∧ Coordinates F e n t b (raw c b w) := by
  obtain ⟨n,u,f⟩ := turn_formula d.dis d.v q
  have x : Move s (b,event s b) t := ⟨q,rfl⟩
  have gd : Good F n t := ⟨d.reg,u,x.valid d.v,x.distinct⟩
  have ht : tip F n t (!b) = dest F m s b := f.evaluate d.dis d.reg d.d
  rw [raw_value d p fit,←ht,ite_eq_right (r.nz gd (gd.tip_mem _) (gd.tip_ne _))]
  refine ⟨n,gd,low _ (r.fits _ (gd.tip_mem _)),?_⟩
  intro y hy
  rw [high _ (r.fits _ (gd.tip_mem _)),p.mates y hy]
  simp only [A,f.fixed]

theorem forward (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) (q : Turn s b t) :
    ∃ n, Good F n t ∧ Coordinates F e n t true (move c w b) := by
  cases b
  · obtain ⟨n,h,k⟩ := raw_step r fit d (p.swap r d) (b := false) q
    exact ⟨n,h,k.swap r h⟩
  · exact raw_step r fit d p q

theorem backward (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) (q : move c w b ≠ 0) :
    ∃ t, Turn s b t := by
  apply can_turn d
  intro h
  apply q
  cases b
  · change PaperExchange.swap (raw c false (PaperExchange.swap w)) = 0
    have p' : Coordinates F e m s false (PaperExchange.swap w) := p.swap r d
    rw [raw_value d p' fit,h,r.root,ite_eq_left rfl]
    rfl
  · change raw c true w = 0
    rw [raw_value d p fit,h,r.root,ite_eq_left rfl]


theorem one_move (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) :
    move c w b ≠ 0 ↔ ∃ t, Turn s b t := by
  refine ⟨backward r fit d p,?_⟩
  rintro ⟨_,q⟩
  obtain ⟨_,g,a⟩ := forward r fit d p q
  exact a.ne r g

/-- The output code on a fixed sequence of winners. -/
theorem encode (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) {as : List Act} (q : Rauzy.Path s as t) :
    ∃ n, Good F n t ∧ Coordinates F e n t true (PaperExchange.replay c w (as.map Prod.fst)) := by
  induction q generalizing m w with
  | nil => exact ⟨m,d,p⟩
  | cons act _ ih =>
    obtain ⟨_,g,a⟩ := forward r fit d p act.1
    rw [List.map_cons,PaperExchange.replay,ite_eq_right (a.ne r g)]
    exact ih g a

/-- Conversely, replay on numbered points lifts with exactly the same
winning rows, including in reducible intermediate states. -/
theorem decode (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) {bs : List Bool}
    (ok : PaperExchange.replay c w bs ≠ 0) :
    ∃ t n as, Rauzy.Path s as t ∧ as.map Prod.fst = bs ∧ Good F n t ∧
      Coordinates F e n t true (PaperExchange.replay c w bs) := by
  induction bs generalizing m s w with
  | nil => exact ⟨s,m,[],.nil _,rfl,d,p⟩
  | cons b bs ih =>
    have valid : move c w b ≠ 0 := fun h => ok (by rw [PaperExchange.replay,ite_eq_left h])
    rw [PaperExchange.replay,ite_eq_right valid] at ok ⊢
    obtain ⟨_,q⟩ := backward r fit d p valid
    obtain ⟨_,g,a⟩ := forward r fit d p q
    obtain ⟨t,n,as,path,h,u,z⟩ := ih g a ok
    exact ⟨t,n,(b,event s b)::as,.cons ⟨q,rfl⟩ path,congrArg (b :: ·) h,u,z⟩

theorem path_iff (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) (bs : List Bool) :
    PaperExchange.replay c w bs ≠ 0 ↔ ∃ t as, Rauzy.Path s as t ∧ as.map Prod.fst = bs := by
  constructor
  · intro ne
    obtain ⟨t,_,as,q,k,_⟩ := decode r fit d p ne
    exact ⟨t,as,q,k⟩
  rintro ⟨t,as,q,rfl⟩
  obtain ⟨_,g,a⟩ := encode r fit d p q
  exact a.ne r g

theorem reach (r : Labeling F e) (fit : Fits F e c) (d : Good F m s)
    (p : Coordinates F e m s true w) {v : Nat} (q : PaperExchange.Path c w v) :
    ∃ t n as, Rauzy.Path s as t ∧ Good F n t ∧ Coordinates F e n t true v := by
  induction q generalizing s m with
  | refl => exact ⟨_,_,_,.nil _,d,p⟩
  | cons b k nz _ ih =>
    subst_vars
    obtain ⟨_,step⟩ := backward r fit d p nz
    obtain ⟨_,g,a⟩ := forward r fit d p step
    obtain ⟨_,_,_,u,v,x⟩ := ih g a
    exact ⟨_,_,(b,event s b)::_,.cons ⟨step,rfl⟩ u,v,x⟩

end Qwe.Rauzy.Diagram.Numbered
