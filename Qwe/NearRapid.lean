import Qwe.NearTransport

namespace Qwe.Rauzy.Near
open Markers
variable {s t u w : State} {d : Expansion} {a : Act} {as : List Act}
    {i j : Nat} {b e f : Bool}

private theorem swapped_dir {bs : List Act}
    (e : bs.map Prod.fst = (as.map Prod.fst).map Bool.not) : runs bs = runs as := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons x xs ih =>
    cases bs with
    | nil => cases e
    | cons y ys =>
      have h := (List.cons.inj e).1
      have j := (List.cons.inj e).2
      have eq := ih j
      cases xs with
      | nil =>
        cases ys
        · rfl
        · cases j
      | cons x' xs =>
        cases ys with
        | nil => cases j
        | cons y' ys =>
          have ey : y'.1 = !x'.1 := (List.cons.inj j).1
          rw [runs,runs,eq,h,ey]
          simp

private theorem init (v : Valid (expandState d s)) (m : Move s a t)
    (dart : Dart s a i e j f) :
    ∃ z c bs, Move (expandState d s) c z ∧ Dart (expandState d s) c i e j f ∧
      Path z bs (expandState d t) ∧ runs bs ≤ 1 := by
  obtain ⟨k,lo,_,bs,p,h⟩ := Lift.move d m v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  generalize expandState d t = tgt at p ⊢
  cases p with
  | nil => rw [List.replicate_succ] at h; contradiction
  | @cons s' z w c bs one tail =>
    rw [List.map_cons,List.replicate_succ] at h
    obtain ⟨g,h⟩ := List.cons.inj h
    refine ⟨z,c,bs,one,?_,tail,Plus.Solid.bound ⟨a.1,fun _ r => (List.mem_replicate.mp (h ▸ r)).2⟩⟩
    obtain ⟨x,y,p,q,left,right,rfl,rfl,rfl,rfl⟩ := dart
    unfold Dart
    rw [g]
    have front {b : Bool} {p : Row} {x : Cell} (h : head s b = x::p) :
        ∃ u : Row, head (expandState d s) b = ⟨x.name,x.sign,(d.fill x.gap).first⟩::u := by
      cases b <;> simp only [head,expandState,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
        rw [h,expandRow_cons] <;> exact ⟨_,rfl⟩
    obtain ⟨_,top⟩ := front left
    obtain ⟨_,bot⟩ := front right
    exact ⟨_,_,_,_,top,bot,rfl,rfl,rfl,rfl⟩

theorem quick_expand {k : Nat} (v : Valid (expandState d s))
    (h : Quick s k i e j f) : Quick (expandState d s) (k+1) i e j f := by
  obtain ⟨t,u,a,as,bs,p,m,q,dart,left,right⟩ := h
  obtain ⟨_,go,fwd,_⟩ := p.lift d v
  obtain ⟨_,_,_,one,x,tail,le⟩ := init (go.valid v) m dart
  obtain ⟨_,back,rv,_⟩ := q.lift d (tail.valid (one.valid (go.valid v)))
  exact ⟨_,_,_,_,_,go,one,tail.append back,x,by omega,
    Nat.le_trans (runs_append_le ..) (by omega)⟩

theorem rapid_expand (v : Valid (expandState d s))
    (h : ∃ t u a as bs, Path s as t ∧ Move t a u ∧ Path u bs s ∧
      Dart t a i e j f ∧ as.length ≤ 31 ∧ bs.length ≤ 31) :
    Rapid (expandState d s) i e j f := by
  obtain ⟨t,u,a,as,bs,p,m,q,dart,left,right⟩ := h
  obtain ⟨_,go,fwd,_⟩ := p.lift d v
  obtain ⟨_,_,_,one,x,tail,le⟩ := init (go.valid v) m dart
  obtain ⟨_,back,rv,_⟩ := q.lift d (tail.valid (one.valid (go.valid v)))
  refine ⟨_,_,_,_,_,go,one,tail.append back,x,?_,Nat.le_trans (runs_append_le ..) ?_⟩
  · have := runs_le_length as; omega
  · have := runs_le_length bs; omega

private theorem rotate {x y : Cell} {q r l endRow : Row} (v : Valid (x::l,(q ++ r) ++ y::endRow))
    (same : y.name = x.name) (sign : y.sign = x.sign) :
    Plus.ExactCost 1 (x::l,(q ++ r) ++ y::endRow) (x::l,(r ++ q) ++ y::endRow) := by
  have nd : ((names q ++ names r) ++ y.name::names endRow).Nodup := by
    simpa [names] using v.2.nodup v.1
  have free (z : Cell) (m : z ∈ q) : x.name ≠ z.name := by
    rw [←same]
    exact ((List.nodup_append.mp nd).2.2 _
      (List.mem_append_left _ (List.mem_map_of_mem m)) _ List.mem_cons_self).symm
  exact (Plus.lift_block same sign free).single v
    ⟨false,fun _ m => (List.mem_replicate.mp m).2⟩

private theorem spin {x y z : Cell} {q r l : Row} (v : Valid (x::l,(y::q) ++ z::r))
    (same : z.name = x.name) (sign : z.sign = x.sign) :
    ∃ t a bs, Move (x::l,(y::q) ++ z::r) a t ∧ Path t bs (x::l,(y::q) ++ z::r) ∧
      a.1 = false ∧ runs bs ≤ 1 := by
  have nd : (y.name::(names q ++ z.name::names r)).Nodup := by
    simpa [names] using v.2.nodup v.1
  have diff : x.name ≠ y.name := fun e => (List.nodup_cons.mp nd).1
    (List.mem_append_right _ (List.mem_cons.mpr (.inl (e.symm.trans same.symm))))
  have rot : Plus.Spin (x::l) ((y::q) ++ z::r) (q ++ y::z::r) := .take diff same sign
  have step : Move (x::l,(y::q) ++ z::r) (Shuffle.step _ false) (x::l,q ++ y::z::r) :=
    ⟨.top rot.win (rot.distinct (v.2.nodup v.1)),rfl⟩
  have v' : Valid (x::l,(q ++ [y]) ++ z::r) := by simpa using step.valid v
  obtain ⟨bs,p,_,le⟩ := rotate (q := q) (r := [y]) (endRow := r) v' same sign
  exact ⟨_,_,_,step,by simpa using p,rfl,le⟩

theorem quick_star {x y z : Cell} {q r l : Row} (v : Valid (x::l,(q ++ y::r) ++ [z]))
    (same : z.name = x.name) (sign : z.sign = x.sign)
    (live : signAt (x::l) y.name = y.sign) :
    Quick (x::l,(q ++ y::r) ++ [z]) 2 x.name x.sign y.name y.sign ∧
    Quick (x::l,(q ++ y::r) ++ [z]) 2 y.name y.sign x.name x.sign := by
  obtain ⟨as,p,_,le⟩ := rotate (q := q) (r := y::r) (endRow := []) v same sign
  have vt := p.valid v
  obtain ⟨bs,back,_,l'⟩ := rotate (q := y::r) (r := q) (endRow := []) vt same sign
  obtain ⟨_,a,cs,one,ret,f,g⟩ := spin (q := r ++ q) (r := []) vt same sign
  constructor
  · refine ⟨_,_,_,_,_,p,one,ret.append back,?_,by omega,Nat.le_trans (runs_append_le ..) (by omega)⟩
    unfold Dart; rw [f]; exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have mem : y.name ∈ names (x::l) := v.2.mem_iff.mpr
    (List.mem_map_of_mem (by simp))
  have ne : x.name ≠ y.name := by
    have nd := v.2.nodup v.1
    simp only [names,List.map_append,List.nodup_append] at nd
    rw [←same]
    exact (nd.2.2 _ (List.mem_append_right _ List.mem_cons_self) _ List.mem_cons_self).symm
  obtain ⟨b,mb,eq⟩ := List.mem_map.mp ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
  obtain ⟨u,w,eqw⟩ := List.append_of_mem mb
  have sg : b.sign = y.sign := (signAt_mem v.1 (List.mem_cons_of_mem _ mb)).symm.trans
    (by rw [eq]; exact live)
  subst l
  have vr : Valid (y::((r ++ q) ++ [z]),(x::u) ++ b::w) := ⟨vt.2.nodup vt.1,vt.2.symm⟩
  obtain ⟨_,a,ds,move,rev,dir,bound⟩ := spin (q := u) (r := w) vr eq sg
  obtain ⟨es,q',ee⟩ := swap_path rev
  have cost : runs es ≤ 1 := by rw [←swapped_dir ee] at bound; exact bound
  have m' : Move _ (Shuffle.step _ (!a.1)) _ := ⟨Shuffle.mirror_move move,rfl⟩
  refine ⟨_,_,_,_,_,p,m',q'.append back,?_,by omega,Nat.le_trans (runs_append_le ..) (by omega)⟩
  unfold Dart Shuffle.step
  simp only [dir,Bool.not_false,Bool.not_true]
  exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩


private theorem rapid_of_quick (h : Quick s 2 i e j f) : Rapid s i e j f := by
  obtain ⟨t,u,a,b,c,p,m,q,r,x,y⟩ := h
  exact ⟨t,u,a,b,c,p,m,q,r,by omega,by omega⟩

theorem star {x y z : Cell} {q r l : Row} (v : Valid (x::l,(q ++ y::r) ++ [z]))
    (same : z.name = x.name) (sign : z.sign = x.sign)
    (live : signAt (x::l) y.name = y.sign) :
    Rapid (x::l,(q ++ y::r) ++ [z]) x.name x.sign y.name y.sign ∧
    Rapid (x::l,(q ++ y::r) ++ [z]) y.name y.sign x.name x.sign := by
  obtain ⟨a,b⟩ := quick_star v same sign live
  exact ⟨rapid_of_quick a,rapid_of_quick b⟩

end Qwe.Rauzy.Near
