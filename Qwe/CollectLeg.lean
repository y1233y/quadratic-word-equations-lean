import Qwe.CollectRead
namespace Qwe.Rauzy.Near.Collect
open Diagram

structure Leg (z : Bool) (k : Nat) (s t : State) : Prop where
  go : Cost k s t
  back : Cost k t s
  keep : ∀ {F m}, Displays F m s → ∃ n, Displays F n t ∧ initial m F.root s.1 = initial n F.root t.1 ∧
    (z = true → n 1 true = m 1 true)

variable {s t a : State} {k l : Nat} {u v w : Row} {z : Bool}

theorem Leg.proper (p : Leg z k s t) (h : Proper s) : Proper t :=
  Collect.proper h p.go p.back

theorem Leg.trans (p : Leg z k s t) (q : Leg z l t a) : Leg z (k+l) s a := by
  refine ⟨p.go.trans q.go,(q.back.trans p.back).mono (by omega),?_⟩
  intro F m d
  obtain ⟨n,e,g,h⟩ := p.keep d
  obtain ⟨n',e',g',h'⟩ := q.keep e
  exact ⟨_,e',g.trans g',fun v => (h' v).trans (h v)⟩

theorem Leg.mono (p : Leg z k s t) (le : k ≤ l) : Leg z l s t :=
  ⟨p.go.mono le,p.back.mono le,p.keep⟩

theorem Leg.swap (p : Leg z k s t) : Leg z k s.swap t.swap := by
  refine ⟨Shuffle.swap_cost p.go,Shuffle.swap_cost p.back,?_⟩
  intro F m d
  have a : Displays F.swap m s := d.swap
  obtain ⟨n,e,g,h⟩ := p.keep a
  exact ⟨_,e.swap,(d.meet.trans g).trans e.meet,h⟩

theorem Leg.of_eq {f : Nat → Nat} {q : Nat → Bool} (e : Equivalent s t)
    (eq : rename f q t = s) (fix : z = true → f 1 = 1 ∧ q 1 = false) : Leg z 0 s t := by
  refine ⟨e.cost,e.symm.cost,?_⟩
  intro F m d
  subst s
  have ini (u : Row) : initial (pull m f q) F.root u = initial m F.root (u.map (paint f q)) := by
    cases u <;> rfl
  have row (u : Row) : gaps (pull m f q) F.root u = gaps m F.root (u.map (paint f q)) := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have ext : exit (pull m f q) x = exit m (paint f q x) := by
        simp only [exit,paint,pull]
        cases x.sign <;> cases q x.name <;> rfl
      rw [List.map_cons,gaps,gaps,ext,ini,ih]
      rfl
  refine ⟨_,⟨(ini _).trans (d.meet.trans (ini _).symm),?_,?_⟩,(ini _).symm,?_⟩
  · rw [row]; exact d.top
  · rw [row]; exact d.bottom
  · intro hz; simp [pull,(fix hz).1,(fix hz).2]

theorem Leg.id (s : State) : Leg z 0 s s :=
  ⟨(Equivalent.refl _).cost,(Equivalent.refl _).cost,fun h => ⟨_,h,rfl,fun _ => rfl⟩⟩

theorem blank_rename (s : State) (f : Nat → Nat) (d : Nat → Bool) :
    blank (rename f d s) = rename f d (blank s) := by
  simp [rename,blank,List.map_map,Function.comp_def,paint,blankCell]

def Plus (l : Row) := ∀ x ∈ l, x.sign = false

theorem stop (s : State) : rename id (fun _ => false) s = s := by
  have e : paint id (fun _ => false) = id := by funext x; simp [paint]
  simp [rename,e]

theorem normalize_full (p : Proper s) (h : blank s = groups z u v w) :
    ∃ t l m n, Leg z 0 s t ∧ blank t = groups z l m n ∧ Plus l ∧ Plus m ∧ Plus n ∧ (u = [] → l = []) ∧ (w = [] → n = []) := by
  let d := signAt (groups z u v w).1
  let a := paint id d
  have nd := ((blank_valid s).mpr p.1).1
  rw [h] at nd
  have false_of (x) (mem : x ∈ (groups z u v w).1) (sg : x.sign = false) :
      d x.name = false := (signAt_mem nd mem).trans sg
  have aa : d 0 = false := false_of A (by simp [groups]) rfl
  have bb : d 2 = false := false_of B₀ (by simp [groups]) rfl
  have cc : d 3 = false := false_of C₀ (by simp [groups]) rfl
  have dd : d 4 = false := false_of D (by simp [groups]) rfl
  have zz (hz : z = true) : d 1 = false := false_of Z (by simp [groups,hz]) rfl
  have ok (l : Row) (sub : l ⊆ (groups z u v w).1) : Plus (l.map a) := by
    intro x hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
    have eq : d y.name = y.sign := signAt_mem nd (sub mem)
    simp [a,paint,eq]
  have old : Equivalent s (rename id d s) := ⟨_,_,fun _ _ e => e,fun j => ⟨j,rfl⟩,rfl⟩
  have re : rename id d (rename id d s) = s := by
    rw [rename_comp]; simp only [Function.comp_id,id_eq,bne_self_eq_false]; exact stop s
  have p' := Leg.of_eq old re (z := z) (fun hz => ⟨rfl,zz hz⟩)
  refine ⟨_,u.map a,v.map a,w.map a,p',?_,ok _ ?_,ok _ ?_,ok _ ?_,fun e => by rw [e]; rfl,fun e => by rw [e]; rfl⟩
  · rw [blank_rename,h]
    cases z
    · simp [a,rename,groups,A,D,B₀,B₁,C₀,C₁,paint,aa,bb,cc,dd,List.map_reverse]
    · simp [a,rename,groups,A,D,B₀,B₁,C₀,C₁,Z,paint,aa,bb,cc,dd,zz rfl,List.map_reverse]
  all_goals intro x m; simp [groups,m]

theorem normalize (p : Proper s) (h : blank s = groups z u v w) :
    ∃ t l m n, Leg z 0 s t ∧ blank t = groups z l m n ∧ Plus l ∧ Plus m ∧ Plus n := by
  obtain ⟨t,l,m,n,e,h,a,b,c,_⟩ := normalize_full p h
  exact ⟨_,_,_,_,e,h,a,b,c⟩

def mirror : Cell → Cell := paint (switch 0 4) (fun i => i == 2 || i == 3)
def mirrorRow (u : Row) := u.reverse.map mirror

theorem mirrored (h : blank s = groups z u v w) :
    ∃ t, Leg z 0 s.swap t ∧
      blank t = groups z (mirrorRow w) (mirrorRow v) (mirrorRow u) := by
  let f := switch 0 4
  let d := fun i => i == 2 || i == 3
  have h1 : ∀ j, f (f j) = j := by intro j; unfold f switch; grind
  have h2 : ∀ j, d (f j) = d j := by intro j; unfold d f switch; grind
  have re : rename f d (rename f d s.swap) = s.swap := by
    rw [rename_comp]; simp only [Function.comp_def,h1,h2,bne_self_eq_false]; exact stop _
  refine ⟨_,Leg.of_eq (involutive 0 4 d _) re (fun _ => ⟨rfl,rfl⟩),?_⟩
  unfold d
  have b : blank s.swap = (groups z u v w).swap := congrArg Prod.swap h
  rw [blank_rename,b]
  cases z <;> simp only [rename,groups,Prod.swap,mirrorRow,mirror,List.map_append,List.map_cons,
    List.map_nil,List.reverse_reverse,List.map_reverse,Bool.false_eq_true,ite_false,ite_true] <;> rfl

end Qwe.Rauzy.Near.Collect
