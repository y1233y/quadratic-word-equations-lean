import Qwe.PaperLinearMarkers
import Qwe.PaperLinearCore

/-! Appendix B.8. Contract all diagonal labels on a path with
standard endpoints, using their original black finishing endpoints
as names. At either endpoint the incomplete portion is a single
rotation. Its inverse is a completion of the same rotation. -/
namespace Qwe.Rauzy.Plain.Linear
variable {u v w z a b : Row} {x y k p q : Nat}

def Turns (q : Nat) (u w : Row) :=
  ∃ a b, u = a ++ [q] ∧ w = b ++ [q] ∧ Rot a b

theorem Turns.refl (p q : Nat) (a : Row) :
    Turns q (p::(a ++ [q])) (p::(a ++ [q])) := ⟨p::a,p::a,rfl,rfl,.refl _⟩

theorem Turns.trans (h : Turns q u v) (g : Turns q v w) : Turns q u w := by
  obtain ⟨a,b,rfl,rfl,f⟩ := h
  obtain ⟨c,d,e,rfl,t⟩ := g
  obtain rfl := List.append_cancel_right e
  exact ⟨a,d,rfl,rfl,f.trans t⟩

theorem Turns.lift (h : Turns q u v) (x : Nat) (ne : q ≠ y) :
    Turns q (attach x y u) (attach x y v) := by
  obtain ⟨_,_,rfl,rfl,c,d,rfl,rfl⟩ := h
  refine ⟨attach x y c ++ attach x y d,attach x y d ++ attach x y c,?_,?_,
    ⟨_,_,rfl,rfl⟩⟩ <;> simp [attach,put,ne]

theorem Turns.walk (h : Turns q u w) (b : Row) : Walk 1 u (q::b) w (q::b) := by
  obtain ⟨_,_,rfl,rfl,c,d,rfl,rfl⟩ := h
  exact Walk.bottom q b c d []

private theorem restore (nd : u.Nodup) (e : after x u = some y) :
    attach x y (cut x u) = u := by
  obtain ⟨a,b,rfl⟩ := after_decompose e
  obtain ⟨_,nd',fresh⟩ := List.nodup_append.mp nd
  have no : y ∉ a := fun m => fresh _ m _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have xo : x ∉ a := fun m => fresh _ m _ List.mem_cons_self rfl
  obtain ⟨ne,miss⟩ := List.nodup_cons.mp nd'
  have pa := attach_miss x no
  have pb := attach_miss x (List.nodup_cons.mp miss).1
  have ca := cut_skip x a xo
  have cb := cut_skip x (y::b) ne
  unfold attach at pa pb ⊢
  unfold cut at ca cb ⊢
  rw [List.filter_append,ca,List.filter_cons,ite_eq_right (by simp),cb]
  simp [pa,pb,put]

/-- An internal marker needs no rotation. A marker at the common
start is moved from immediately before q to the front of the top row. -/
private theorem detach (d : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) :
    ∃ y, q ≠ y ∧
      Turns q (p::(a ++ [q])) (attach x y (cut x (p::(a ++ [q])))) ∧
      q::(b ++ [p]) = attach x y (cut x (q::(b ++ [p]))) := by
  obtain ⟨xp,xq⟩ := d.inner h
  rcases d with ⟨i,l,r⟩|⟨l,r⟩
  · have ne : q ≠ i := by rintro rfl; exact after_ne h.flip.nodup r
    exact ⟨i,ne,by rw [restore h.nodup l]; exact .refl ..,(restore h.flip.nodup r).symm⟩
  · have qp : q ≠ p := fun f => (List.nodup_cons.mp h.nodup).1 (by simp [f])
    refine ⟨p,qp,?_,(restore (y := p) h.flip.nodup r).symm⟩
    obtain ⟨_,t,rfl⟩ := (after_form h.nodup (y := q) l xp).resolve_right (fun e => e.1 rfl)
    have nd := h.nodup
    simp only [List.append_assoc,List.singleton_append] at nd ⊢
    have miss : x ∉ t :=
      fun m => (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ m _ List.mem_cons_self rfl
    have no := cut_skip x t miss
    have px : p ∉ t ++ [q] := by
      have f := (List.nodup_cons.mp nd).1
      simp at f ⊢; grind
    have pa := attach_miss x px
    have eq : cut x (p::(t ++ [x,q])) = p::(t ++ [q]) := by
      unfold cut at no ⊢; simp [no,Ne.symm xp,Ne.symm xq]
    rw [eq,attach,List.flatMap_cons,show (t ++ [q]).flatMap (put x p) = _ from pa]
    exact ⟨(p::t) ++ [x],x::p::t,by simp,by simp [put],⟨p::t,[x],rfl,rfl⟩⟩

abbrev Words := Nat → Row

def decorate (X : Words) (u : Row) := u.flatMap fun i => X i ++ [i]
def insert (X : Words) (x y i : Nat) :=
  attach x y (X i) ++ (if i = y then [x] else [])

theorem attach_all (X : Words) (x y : Nat) (u : Row) :
    decorate (insert X x y) u = attach x y (decorate X u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    unfold decorate attach at ih ⊢
    rw [List.flatMap_cons,ih]
    by_cases h : i = y <;> simp [insert,attach,put,h]

structure Assignment (q : Nat) (u v a b : Row) (X : Words) : Prop where
  top : Turns q u (decorate X a)
  bot : v = decorate X b

private theorem extend {X : Words} {c d : Row}
    (diag : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p])))
    (a' : Assignment q (cut x (p::(a ++ [q]))) (cut x (q::(b ++ [p]))) c d X) :
    ∃ Y, Assignment q (p::(a ++ [q])) (q::(b ++ [p])) c d Y := by
  obtain ⟨y,ne,t,e⟩ := detach diag h
  exact ⟨insert X x y,by rw [attach_all]; exact t.trans (a'.top.lift x ne),
    by rw [attach_all,←a'.bot]; exact e⟩

private theorem noop (p q : Nat) (a b : Row) :
    Assignment q (p::(a ++ [q])) (q::(b ++ [p]))
      (p::(a ++ [q])) (q::(b ++ [p])) (fun _ => []) := by
  have eq (r : Row) : decorate (fun _ => []) r = r := by simp [decorate]
  exact ⟨by rw [eq]; exact .refl ..,by rw [eq]⟩

theorem contract_all {a b : Row} {k : Nat} (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) {c d : Row}
    (path : Walk k (p::(a ++ [q])) (q::(b ++ [p])) (p::(c ++ [q])) (q::(d ++ [p]))) :
    ∃ U V W Z X Y j, Basic U V ∧ StdForm U V ∧ StdForm W Z ∧ Clean U V ∧
      Walk j U V W Z ∧ Assignment q (p::(a ++ [q])) (q::(b ++ [p])) U V X ∧
      Assignment q (p::(c ++ [q])) (q::(d ++ [p])) W Z Y := by
  by_cases clean : Clean (p::(a ++ [q])) (q::(b ++ [p]))
  · exact ⟨_,_,_,_,_,_,_,h,⟨_,_,_,_,rfl,rfl⟩,⟨_,_,_,_,rfl,rfl⟩,clean,
      path,noop ..,noop ..⟩
  simp only [Clean,Classical.not_forall,Classical.not_not] at clean
  obtain ⟨x,diag⟩ := clean
  obtain ⟨j,_,sl⟩ := path.slides h
  obtain ⟨diag',proj⟩ := sl.contract h diag
  obtain ⟨xp,xq⟩ := diag.inner h
  have len := cut_shorter diag h
  have next := h.cut x
  rw [cut_form xp xq,cut_form xq xp] at next proj
  rw [cut_form xp xq] at len
  have decrease : (cut x a).length < a.length := by simp at len; omega
  rw [cut_form xp xq,cut_form xq xp] at proj
  obtain ⟨U,V,W,Z,X,Y,i,g,st,ed,free,go,src,dst⟩ := contract_all next proj
  rw [←cut_form xp xq,←cut_form xq xp] at src dst
  obtain ⟨X',one⟩ := extend diag h src
  obtain ⟨Y',two⟩ := extend diag' (path.basic h) dst
  exact ⟨_,_,_,_,_,_,_,g,st,ed,free,go,one,two⟩
termination_by a.length
decreasing_by exact decrease

end Qwe.Rauzy.Plain.Linear
