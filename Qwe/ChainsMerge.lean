import Qwe.Matching
import Qwe.ChainsEquiv

/-! Recover an adjacency from a parallel edge. At the common start
two initial pins can coincide. Away from that point, pins are injective. -/
namespace Qwe.Rauzy.Chains.Merge
open Diagram

variable {F : Frame} {m : Place} {s : State} {x y : Cell} {a b z : Point}
  {i j : Nat} {p q : Bool} {w u v : Row} {g : Signed.Row}

private theorem unique_image {A B : Type} {l : List A} {f : A → B} {i j : A}
    (nd : (l.map f).Nodup) (hi : i ∈ l) (hj : j ∈ l) (eq : f i = f j) : i = j := by
  induction l with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with ei|mi <;> rcases List.mem_cons.mp hj with ej|mj
    · exact ei.trans ej.symm
    · exact False.elim (absent (List.mem_map.mpr ⟨j,mj,eq.symm.trans (congrArg f ei)⟩))
    · exact False.elim (absent (List.mem_map.mpr ⟨i,mi,eq.trans (congrArg f ej)⟩))
    · exact ih tail mi mj

private theorem pin_mem (hi : i ∈ names u) (sign : Bool) :
    (i,sign) ∈ pins u := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
  refine List.mem_flatMap.mpr ⟨c,hc,?_⟩
  cases c.sign <;> cases sign <;> simp

theorem pin_inj (dis : Displays F m s) (reg : Regular F)
    (hi : i ∈ names s.1) (hj : j ∈ names s.1)
    (ok : m i p ≠ initial m F.root s.1) (eq : m i p = m j q) :
    i = j ∧ p = q := by
  have nd := (dis.top.map Prod.fst).symm.nodup reg.top
  have left := pin_mem hi p
  have right := pin_mem hj q
  rcases s with ⟨_ | ⟨h,t⟩,r⟩
  · contradiction
  let f := fun c : Nat × Bool => m c.1 c.2
  let ps := (h.name,!h.sign) :: pins t
  have rest : (ps.map f).Nodup := by
    have e := List.cons.inj (sources m F.root (h::t))
    exact (List.nodup_append.mp (e.2.symm ▸ nd)).1
  have usePin {c : Nat × Bool} (e : c ∈ pins (h::t)) (ne : f c ≠ m h.name h.sign) :
      c ∈ ps := (List.mem_cons.mp e).resolve_left (fun z => ne (congrArg f z))
  exact Prod.mk.inj (unique_image rest (usePin left ok)
    (usePin right (fun e => ok (eq.trans e))) eq)

def At (m : Place) (l : Row) (a b : Point) (g : Signed.Row) : Prop :=
  ∃ u x y v, l = u ++ x::y::v ∧ exit m x = a ∧ entry m y = b ∧ x.gap = g

theorem adjacent (h : (a,b,g) ∈ gaps m z u) (na : a ≠ z) (nb : b ≠ z) :
    At m u a b g ∨ At m u b a (Signed.bar g) := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rcases List.mem_append.mp h with here|there
    · simp only [both,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at here
      cases u with
      | nil =>
        rcases here with eq|eq
        · exact False.elim (nb eq.2.1)
        · exact False.elim (na eq.1)
      | cons y v =>
        rcases here with ⟨e,f,rfl⟩|⟨e,f,rfl⟩
        · exact .inl ⟨[],x,y,v,rfl,e.symm,f.symm,rfl⟩
        · exact .inr ⟨[],x,y,v,rfl,f.symm,e.symm,by simp⟩
    · rcases ih there with ⟨l,y,c,r,eq,t⟩ | ⟨l,y,c,r,eq,t⟩
      · exact .inl ⟨x::l,y,c,r,congrArg (List.cons x) eq,t⟩
      · exact .inr ⟨x::l,y,c,r,congrArg (List.cons x) eq,t⟩

def edge (x y : Cell) (neg : Bool) (g j : Signed.Row) : Row :=
  Shuffle.chain neg [⟨x.name,x.sign,g⟩] y j

/-- The top row fixes the reference direction of the chain. -/
theorem parallel_reads (dis : Displays F m s) (reg : Regular F) (v : Valid s)
    (ab : (a,b,g) ∈ F.top) {j : Signed.Row} (bb : (a,b,j) ∈ F.bottom)
    (na : a ≠ F.root) (nb : b ≠ F.root)
    (free : a ≠ initial m F.root s.1) (free' : b ≠ initial m F.root s.1) :
    ∃ x y u w p q d k,
      s = (u ++ x::y::w, p ++ edge x y d (if exit m x = a then j else Signed.bar j) k ++ q) ∧
      ((exit m x = a ∧ entry m y = b ∧ x.gap = g) ∨
       (exit m x = b ∧ entry m y = a ∧ x.gap = Signed.bar g)) := by
  have aux {r t : Point} {h : Signed.Row}
      (good : r ≠ initial m F.root s.1) (ok : t ≠ initial m F.root s.1)
      (nr : r ≠ F.root) (nt : t ≠ F.root)
      (top : At m s.1 r t h) {gap : Signed.Row} (bot : (r,t,gap) ∈ F.bottom) :
      ∃ x y u w p q d k, s = (u ++ x::y::w,p ++ edge x y d gap k ++ q) ∧
        exit m x = r ∧ entry m y = t ∧ x.gap = h := by
    obtain ⟨u,x,y,w,left,ex,ey,hx⟩ := top
    have mx : x.name ∈ names s.1 := by simp [left,names]
    have my : y.name ∈ names s.1 := by simp [left,names]
    have xn := fun eq => good (ex.symm.trans eq)
    have yn := fun eq => ok (ey.symm.trans eq)
    rcases adjacent (dis.bottom.mem_iff.mpr bot) nr nt with
      ⟨p,c,e,q,right,ec,ee,hc⟩ | ⟨p,c,e,q,right,ec,ee,hc⟩
    · have mc := v.2.mem_iff.mpr (show c.name ∈ names s.2 by simp [right,names])
      have me := v.2.mem_iff.mpr (show e.name ∈ names s.2 by simp [right,names])
      obtain ⟨cx,cs⟩ := pin_inj dis reg mx mc xn (ex.trans ec.symm)
      obtain ⟨ey',es⟩ := pin_inj dis reg my me yn (ey.trans ee.symm)
      have xy : x.sign = c.sign := by simpa using congrArg Bool.not cs
      refine ⟨x,y,u,w,p,q,false,e.gap,Prod.ext left (right.trans ?_),ex,ey,hx⟩
      simp [edge,Shuffle.chain,cx,xy,ey',es,←hc]
    · have mc := v.2.mem_iff.mpr (show c.name ∈ names s.2 by simp [right,names])
      have me := v.2.mem_iff.mpr (show e.name ∈ names s.2 by simp [right,names])
      obtain ⟨cx,cs⟩ := pin_inj dis reg mx me xn (ex.trans ee.symm)
      obtain ⟨ey',es⟩ := pin_inj dis reg my mc yn (ey.trans ec.symm)
      refine ⟨x,y,u,w,p,q,true,e.gap,Prod.ext left (right.trans ?_),ex,ey,hx⟩
      simp [edge,Shuffle.chain,cx,cs,ey',es,←hc]
  rcases adjacent (dis.top.mem_iff.mpr ab) na nb with top|top
  · obtain ⟨x,y,u,w,p,q,d,k,eq,e,f,h⟩ := aux free free' na nb top bb
    exact ⟨x,y,u,w,p,q,d,k,by rwa [ite_eq_left e],.inl ⟨e,f,h⟩⟩
  · have ne : b ≠ a := by
      have h := (dis.gap_perfect reg false).paired
        (List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) ab)
      exact h.1.symm
    obtain ⟨x,y,u,w,p,q,d,k,eq,e,f,h⟩ :=
      aux free' free nb na top (dis.reverse (b := true) bb)
    exact ⟨x,y,u,w,p,q,d,k,by rwa [ite_eq_right (fun z => ne (e.symm.trans z))],.inr ⟨e,f,h⟩⟩

def merged (x y : Cell) (h : Signed.Row) : Deck :=
  ⟨fun i => if i = y.name then [⟨x.name,x.sign,x.gap,h⟩] else [],
   fun i => if i = y.name then y else ⟨i,false,[]⟩⟩

def fold (y : Cell) (u w p q : Row) (d : Bool) (k : Signed.Row) : State :=
  (u ++ ⟨y.name,false,y.gap⟩ :: w, p ++ ⟨y.name,d,k⟩ :: q)

theorem form (x y : Cell) (d : Bool) (h k : Signed.Row) :
    names (edge x y d h k) =
      if d then [y.name,x.name] else [x.name,y.name] := by
  rw [edge,Shuffle.chain_names]
  cases d <;> rfl

private theorem untouched (x y : Cell) (h : Signed.Row) (b : Bool) (absent : y.name ∉ names u) :
    u.flatMap ((merged x y h).read b) = u := by
  induction u with
  | nil => rfl
  | cons z w ih =>
    have ne : z.name ≠ y.name := fun e => absent (List.mem_cons.mpr (.inl e.symm))
    have out : ((merged x y h).read b) z = [z] := by
      unfold Deck.read
      cases e : z.sign <;> simp [merged,ne,Shuffle.chain,Shuffle.atoms] <;>
        cases z <;> simp_all
    rw [List.flatMap_cons,out,ih (fun m => absent (List.mem_cons_of_mem _ m))]
    rfl

private theorem no (nd : (names (u ++ w ++ v)).Nodup) (mem : i ∈ names w) :
    i ∉ names u ∧ i ∉ names v := by
  simp only [names,List.map_append,List.nodup_append] at nd
  exact ⟨fun ma => nd.1.2.2 i ma i mem rfl,
    fun mb => nd.2.2 i (List.mem_append_right _ mem) i mb rfl⟩

variable {r t : Row} {h k : Signed.Row} {d : Bool}

theorem expand_fold (val : Valid (u ++ x::y::w, r ++ edge x y d h k ++ t)) :
    (merged x y h).expand (fold y u w r t d k) =
      (u ++ x::y::w, r ++ edge x y d h k ++ t) := by
  have nd : (names (u ++ [x,y] ++ w)).Nodup := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using val.1
  obtain ⟨a,b⟩ := no nd (show y.name ∈ names [x,y] by simp [names])
  obtain ⟨c,e⟩ := no (val.2.nodup val.1) (show y.name ∈ names (edge x y d h k) by
    rw [form]; split <;> simp)
  simp only [fold,Deck.expand,Chains.expand,List.flatMap_append,List.flatMap_cons,
    untouched x y h _ a,untouched x y h _ b,untouched x y h _ c,untouched x y h _ e]
  have own : (merged x y h).read false ⟨y.name,false,y.gap⟩ = [x,y] := by
    simp [Deck.read,merged,Shuffle.chain,Shuffle.atoms,Shuffle.project]
  have mate : (merged x y h).read true ⟨y.name,d,k⟩ = edge x y d h k := by
    simp [Deck.read,merged,edge,Shuffle.atoms,Shuffle.project]
  rw [own,mate,List.append_assoc]; rfl

theorem valid_fold (val : Valid (u ++ x::y::w, r ++ edge x y d h k ++ t)) :
    Valid (fold y u w r t d k) := by
  have top : (names (u ++ x::y::w)).Perm (x.name :: names (fold y u w r t d k).1) := by
    simp only [names,List.map_append,List.map_cons,fold]
    exact List.perm_middle
  have bot : (names (r ++ edge x y d h k ++ t)).Perm
      (x.name :: names (fold y u w r t d k).2) := by
    have eq : names (r ++ edge x y d h k ++ t) = names r ++ names (edge x y d h k) ++ names t := by
      simp [names]
    rw [eq,form]
    simp only [fold,names,List.map_append,List.map_cons,List.append_assoc]
    split
    · exact ((List.Perm.swap ..).append_left _).trans List.perm_middle
    · exact List.perm_middle
  exact ⟨(List.nodup_cons.mp (top.nodup val.1)).2,
    (top.symm.trans (val.2.trans bot)).cons_inv⟩

theorem distinct_of_irred (val : Valid s) (ir : Irred s) (size : 1 < s.1.length) :
    Distinct s := by
  have e : 0 < (names s.1).length := by simp [names]; omega
  have f : 0 < (names s.2).length := by rwa [←val.2.length_eq]
  have diff := ir 1 (by decide) size
  unfold Distinct Negative.Distinct forget strip
  dsimp only
  cases l : names s.1 with
  | nil => rw [l] at e; contradiction
  | cons i u =>
    cases r : names s.2 with
    | nil => rw [r] at f; contradiction
    | cons j v =>
      rw [l,r] at diff
      exact ⟨i,j,u,v,rfl,rfl,fun eq => diff (by subst j; exact .rfl)⟩

theorem contract (val : Valid (u ++ x::y::w, r ++ edge x y d h k ++ t))
    (ir : Irred (u ++ x::y::w, r ++ edge x y d h k ++ t))
    (size : 2 < (u ++ x::y::w).length) :
    let s' := fold y u w r t d k
    Valid s' ∧ Distinct s' ∧ Irred s' ∧
    (merged x y h).expand s' = (u ++ x::y::w, r ++ edge x y d h k ++ t) := by
  let s' := fold y u w r t d k
  have eq := expand_fold val
  have dis := (merged x y h).disjoint_of_expanded (s := s') (by rw [eq]; exact val)
  have ok := ((merged x y h).model (s := s') dis).contract_irred (by
    change Irred ((merged x y h).expand s')
    rw [eq]; exact ir)
  have len : 1 < s'.1.length := by simp [s',fold] at *; omega
  exact ⟨valid_fold val,distinct_of_irred (valid_fold val) ok len,ok,eq⟩

end Qwe.Rauzy.Chains.Merge
