import Qwe.PaperAutomorphism
import Qwe.GapLabels

/-! §6.2. Equivariance of ordinary moves on the points. Renaming at
the end of a lap only changes the coordinates used to index the pins.
Repeated laps act by successive powers of one rooted automorphism. -/
namespace Qwe.Rauzy.Paper
open Diagram Near Marked Round

variable {F : Frame} {m n : Place} {s t u w : State} {as : List Act}
  {a : Act} {f : Point → Point}

private def stepPins (m : Place) (z : Point) (s : State) (b : Bool) :=
  advance m z (side s b) (side s (!b))

private theorem step_display (v : Valid s) (d : Displays F m s) (x : Move s a t) :
    Displays F (stepPins m F.root s a.1) t := by
  have aux {G : Frame} {r l l' : Row} (q : Valid (r,l)) (h : Displays G m (r,l))
      (win : Win r l l') : Displays G (advance m G.root r l) (r,l') := by
    have e := win_advance win q h.meet
    exact ⟨e.start.trans e.meet.symm,e.retained.symm ▸ h.top,e.changed.trans h.bottom⟩
  obtain ⟨b,ev⟩ := a
  obtain ⟨turn,_⟩ := x
  change Turn s b t at turn
  cases turn with
  | top win _ => exact aux v d win
  | bottom win _ => exact (aux ⟨v.2.nodup v.1,v.2.symm⟩ d.swap win).swap

private theorem aligned_move (v : Valid s) (_d : Displays F m s)
    (x : Move s a t) (h : Align F s m u n f) :
    ∃ w, Move u a w ∧ Align F t (stepPins m F.root s a.1) w (stepPins n F.root u a.1) f := by
  have same : Bare s u := by rw [Bare,h.same]; exact Equivalent.refl _
  have vu := same.valid v
  have q : Turn (fill (contents s) (tagged s)) a.1 t := by
    rw [fill_tagged v]; exact x.1
  obtain ⟨w,y,eq⟩ := unfill_turn _ q
  have tag : tagged s = tagged u := by
    have fix (r : State) : tagged (blank r) = tagged r := by
      simp [tagged,blank,List.map_map,Function.comp_def,labelCell,blankCell]
    rw [←fix s,h.same,fix]
  have act : Move u a (fill (contents u) w) := by
    have k := y.fill (contents u)
    rw [tag,fill_tagged vu] at k
    refine ⟨k,x.2.trans ?_⟩
    have j := event_fill (contents s) (tagged s) a.1
    rw [fill_tagged v,tag] at j
    exact j.trans ((event_fill (contents u) (tagged u) a.1).symm.trans
      (by rw [fill_tagged vu]))
  refine ⟨_,act,step_display vu h.target act,?_,h.root,?_⟩
  · rw [←eq]
    simp [blank,fill,List.map_map,Function.comp_def,blankCell,fillCell]
  intro i hi b
  have mem := x.1.order.1.mem_iff.mpr hi
  have rows (c : Bool) :
      (side s c).map blankCell = (side u c).map blankCell := by
    cases c
    · exact congrArg Prod.fst h.same
    · exact congrArg Prod.snd h.same
  have fromSide (c : Bool) : names (side s c) ⊆ names s.1 := by
    cases c
    · exact List.Subset.refl _
    · exact v.2.symm.subset
  have start : f (initial m F.root (side s (!a.1)).tail) =
      initial n F.root (side u (!a.1)).tail := by
    have r := rows (!a.1)
    have r' := congrArg List.tail r
    rw [←List.map_tail,←List.map_tail] at r'
    rw [←Rigid.same_initial n _ r']
    have sub := fromSide (!a.1)
    cases e : side s (!a.1) with
    | nil => exact h.root
    | cons c cs =>
      rw [e] at sub
      cases cs with
      | nil => exact h.root
      | cons y ys => exact h.pins _ (sub (List.mem_cons_of_mem _ List.mem_cons_self)) _
  unfold stepPins
  have r := rows a.1
  cases e : side s a.1 <;> cases g : side u a.1 <;>
    simp only [e,g,List.map_cons,List.map_nil,List.cons.injEq,blankCell,Cell.mk.injEq] at r
  · exact h.pins _ mem _
  · contradiction
  · contradiction
  simp only [advance,shift,r.1.1,r.1.2.1]
  split
  · exact start
  exact h.pins _ mem _

theorem commutes (p : Path s as t) (v : Valid s) (d : Displays F m s) :
    ∃ l, Displays F l t ∧ ∀ u n f, Align F s m u n f →
      ∃ w k, Path u as w ∧ Align F t l w k f := by
  induction p generalizing m with
  | nil => exact ⟨_,d,fun _ _ _ h => ⟨_,_,.nil _,h⟩⟩
  | cons x _ ih =>
    obtain ⟨l,dl,go⟩ := ih (x.valid v) (step_display v d x)
    refine ⟨l,dl,?_⟩
    intro u n f h
    obtain ⟨_,y,k⟩ := aligned_move v d x h
    obtain ⟨w,z,path,last⟩ := go _ _ _ k
    exact ⟨w,z,.cons y path,last⟩

private theorem initial_pull (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    initial (pull m f d) z u = initial m z (u.map (paint f d)) := by
  cases u <;> rfl

private theorem gaps_pull (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    gaps (pull m f d) z u = gaps m z (u.map (paint f d)) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,gaps,initial_pull,ih]
    have eq : exit (pull m f d) x = exit m (paint f d x) := by
      unfold exit paint pull
      cases x.sign <;> cases d x.name <;> simp
    rw [eq]
    rfl

private theorem placed {g : Nat → Nat} {b : Nat → Bool}
    (d : Displays F m (rename g b t)) : Displays F (pull m g b) t :=
  ⟨(initial_pull _ _ _ _ _).trans (d.meet.trans (initial_pull _ _ _ _ _).symm),
    by rw [gaps_pull]; exact d.top,by rw [gaps_pull]; exact d.bottom⟩

private theorem restore_names {g : Nat → Nat} {b : Nat → Bool}
    (inj : ∀ i j, g i = g j → i = j) (sur : ∀ i, ∃ j, g j = i)
    (form : rename g b (blank s) = blank t) :
    ∃ u, blank s = blank u ∧ rename g b u = t := by
  let k := fun i => Classical.choose (sur i)
  have gk : ∀ i, g (k i) = i := fun i => Classical.choose_spec (sur i)
  have kg : ∀ i, k (g i) = i := fun i => inj _ _ (gk (g i))
  refine ⟨rename k (b ∘ k) t,?_,?_⟩
  · have e : blank (rename k (b ∘ k) t) = rename k (b ∘ k) (blank t) := by
      simp [rename,blank,List.map_map,Function.comp_def,paint,blankCell]
    rw [e,←form,rename_comp]
    have idp : paint (k ∘ g) (fun i => b i != (b ∘ k) (g i)) = id := by
      funext x; simp [paint,kg]
    rw [rename,idp]; simp
  rw [rename_comp]
  have idp : paint (g ∘ k) (fun i => (b ∘ k) i != b (k i)) = id := by
    funext x; simp [paint,gk]
  rw [rename,idp]; simp

/-- The repeated copies are paths on the original names. Only the
record of their positions is put in the initial naming convention. -/
theorem laps_valid (p : Path s as t) (v : Valid s) (distinct : Distinct s) (h : Bare s t) :
    ∃ j, j+1 ≤ factorial (2*s.1.length) ∧ ∃ w, Repeats as j t w ∧ Equivalent w s := by
  obtain ⟨reg,len,m,d⟩ := frame_ok v distinct
  obtain ⟨l,dl,any⟩ := commutes p v d
  obtain ⟨g,b,inj,sur,form⟩ := h
  obtain ⟨z,base,ez⟩ := restore_names inj sur form
  have dz : Displays _ (pull l g b) z := placed (ez.symm ▸ dl)
  obtain ⟨f,action⟩ := align_valid d reg v distinct dz base
  obtain ⟨j,cap,ord⟩ := automorphism_order (permutes_valid action reg v distinct d)
  have repeated (i : Nat) :
      ∃ w r n, Repeats as i t w ∧ Equivalent r w ∧ Align (frame s) s m r n (iterate f (i+1)) := by
    induction i with
    | zero =>
      exact ⟨t,z,_,.nil _,⟨g,b,inj,sur,ez⟩,action⟩
    | succ i ih =>
      obtain ⟨w,r,n,rep,eq,a⟩ := ih
      obtain ⟨y,k,path,act⟩ := any r n _ a
      obtain ⟨r',hr',ey⟩ := restore_names inj sur (form.trans act.same)
      have dy : Displays _ (pull k g b) r' := placed (ey.symm ▸ act.target)
      obtain ⟨g',b',inj',sur',rfl⟩ := eq
      obtain ⟨bs,path',same⟩ := path.transport inj' b'
      refine ⟨_,r',_,.next rep ⟨bs,path',same⟩,Equivalent.trans
        ⟨g,b,inj,sur,ey⟩ ⟨g',b',inj',sur',rfl⟩,dy,hr',?_,?_⟩
      · change iterate f (i+1) (f _) = _
        rw [action.root,a.root]
      intro x hx sign
      change iterate f (i+1) (f _) = _
      rw [action.pins x hx]
      have hx' : g x ∈ names t.1 := by
        rw [←ez]
        simp only [rename,names_paint]
        have hnames : names s.1 = names z.1 := by
          simpa [names,blank,List.map_map,Function.comp_def,blankCell] using
            congrArg (fun s : State => names s.1) base
        exact List.mem_map_of_mem (hnames ▸ hx)
      exact act.pins _ hx' _
  obtain ⟨w,r,n,rep,eq,a⟩ := repeated j
  have self : Align (frame s) s m s m id := ⟨d,rfl,rfl,fun _ _ _ => rfl⟩
  have same := self.equal_valid a v reg (fun x h => (ord x h).symm) d v distinct
  rw [len] at cap
  exact ⟨j,cap,w,rep,same.symm ▸ eq.symm⟩

theorem laps (p : Path s as t) (v : Proper s) (h : Bare s t) :
    ∃ j, j+1 ≤ factorial (2*s.1.length) ∧ ∃ w, Repeats as j t w ∧ Equivalent w s :=
  laps_valid p v.1 v.2.1 h

end Qwe.Rauzy.Paper
