import Qwe.MatchingLinked

/-! §13.1. If the two gap matchings agree at the root of an
irreducible pair, each row ends in the opposite of the other head.
Their common root partner is the common start h. Either move
changes h while leaving the two gap matchings unchanged. -/
namespace Qwe.Rauzy.Diagram
variable {F : Frame} {m : Place} {w u l l' v : Row} {x y a b : Cell}
    {s t : State}

theorem exit_root (d : Displays F m s) (r : Regular F) (sideBit : Bool)
    (split : side s sideBit = w ++ [x]) :
    partner (endpoints (F.row sideBit)) F.root = exit m x := by
  apply (d.gap_perfect r sideBit).get
  apply List.mem_map.mpr
  refine ⟨(F.root,exit m x,Signed.bar x.gap), (d.row sideBit).mem_iff.mp ?_,rfl⟩
  rw [split,gaps_append]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem ends_regular (d : Displays F m s) (r : Regular F)
    (j : Bool) (e : side s j = x::w) : (exit m x :: ends m w).Nodup := by
  have nd := ((d.row j).map Prod.fst).symm.nodup (r.row_nodup j)
  rw [e] at nd
  have eq := sources m F.root (x::w)
  have hy : (exit m x :: ends m w) ++ [F.root] = (gaps m F.root (x::w)).map Prod.fst :=
    (List.cons.inj eq).2
  exact (List.nodup_append.mp (hy.symm ▸ nd)).1

theorem ends_append (m : Place) (u v : Row) : ends m (u ++ v) = ends m u ++ ends m v := by
  simp [ends,pins,List.flatMap_append]

theorem ends_pin {i : Nat} (m : Place) (j : Bool) (h : i ∈ names w) :
    m i j ∈ ends m w := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  refine ⟨(c.name,j),List.mem_flatMap.mpr ⟨c,hc,?_⟩,rfl⟩
  cases c.sign <;> cases j <;> simp

theorem last_ne (vld : Valid (x::(w++[a]), u++[b]))
    (i : Irred (x::(w++[a]), u++[b])) : a.name ≠ b.name := by
  intro eq
  have perm : (names (x::w) ++ [b.name]).Perm (names u ++ [b.name]) := by
    simpa [names,eq] using vld.2
  have p : (names (x::w)).Perm (names u) :=
    ((List.perm_append_comm (l₁ := [b.name])).trans
      (perm.trans List.perm_append_comm)).cons_inv
  apply i (names (x::w)).length (by simp [names]) (by simp [names])
  have len := p.length_eq
  change ((names (x::(w++[a]))).take _).Perm ((names (u++[b])).take _)
  rw [show names (x::(w++[a])) = names (x::w) ++ [a.name] by simp [names],
    show names (u++[b]) = names u ++ [b.name] by simp [names],List.take_left,
    len,List.take_left]
  exact p

theorem forced_last (dis : Displays F m (x::(w++[a]),u++[b]))
    (r : Regular F) (vld : Valid (x::(w++[a]),u++[b])) (i : Irred (x::(w++[a]),u++[b]))
    (eq : T F F.root = B F F.root) :
    b.name = x.name ∧ b.sign = !x.sign := by
  have atEnd : T F F.root = exit m a := exit_root (w := x::w) dis r false rfl
  have botEnd : B F F.root = exit m b := exit_root (w := u) dis r true rfl
  have collide := atEnd.symm.trans (eq.trans botEnd)
  have nd := ends_regular (x := x) (w := w ++ [a]) dis r false rfl
  rw [ends_append,←List.cons_append,List.nodup_append] at nd
  have miss : exit m b ∉ exit m x :: ends m w := by
    intro mem
    exact nd.2.2 _ mem _ (List.mem_cons_of_mem _ List.mem_cons_self) collide.symm
  have mem : b.name ∈ names (x::(w++[a])) := vld.2.mem_iff.mpr (by simp [names])
  have same : b.name = x.name := by
    rcases List.mem_cons.mp mem with h|h
    · exact h
    rw [List.map_append] at h
    rcases List.mem_append.mp h with h|h
    · exact False.elim (miss (List.mem_cons_of_mem _ (ends_pin m _ h)))
    · exact False.elim (last_ne vld i (List.mem_singleton.mp h).symm)
  refine ⟨same,?_⟩
  have ne : b.sign ≠ x.sign := by
    intro e
    exact miss (List.mem_cons.mpr (.inl (by simp [exit,same,e])))
  revert ne
  cases b.sign <;> cases x.sign <;> decide

theorem parallel_tail (dis : Displays F m (x::w,y::l)) (r : Regular F)
    (vld : Valid (x::w,y::l)) (ne : x.name ≠ y.name)
    (i : Irred (x::w,y::l)) (eq : T F F.root = B F F.root) :
    ∃ u b, l = u ++ [b] ∧ b.name = x.name ∧ b.sign = !x.sign := by
  have m₁ : y.name ∈ names (x::w) := vld.2.mem_iff.mpr List.mem_cons_self
  have m₂ : x.name ∈ names (y::l) := vld.2.mem_iff.mp List.mem_cons_self
  rcases List.eq_nil_or_concat w with e|⟨p,a,hw⟩
  · subst w
    exact False.elim (ne (List.mem_singleton.mp m₁).symm)
  rcases List.eq_nil_or_concat l with e|⟨q,b,hl⟩
  · subst l
    exact False.elim (ne (List.mem_singleton.mp m₂))
  rw [List.concat_eq_append] at hw hl
  subst w l
  exact ⟨q,b,rfl,forced_last (u := y::q) dis r vld i eq⟩

theorem root_start (dis : Displays F m (x::w,y::l)) (r : Regular F)
    (vld : Valid (x::w,y::l)) (ne : x.name ≠ y.name)
    (i : Irred (x::w,y::l)) (eq : T F F.root = B F F.root) :
    T F F.root = entry m x := by
  obtain ⟨p,b,rfl,e,f⟩ := parallel_tail dis r vld ne i eq
  have atEnd : B F F.root = exit m b := exit_root (w := y::p) dis r true rfl
  rw [eq,atEnd,exit,e,f,Bool.not_not]
  rfl

/-- The opposite final occurrence of the winning head is negative,
so the shared root partner is h in either choice of winning row. -/
theorem common_root_partner (dis : Displays F m (w,l)) (r : Regular F)
    (v : Valid (w,l)) (d : Distinct (w,l)) (i : Irred (w,l))
    (eq : T F F.root = B F F.root) : B F F.root = initial m F.root l := by
  obtain ⟨a,b,u,t,hx,hy,ne⟩ := d
  cases w with
  | nil => contradiction
  | cons x w =>
    cases l with
    | nil => contradiction
    | cons y l =>
      have diff : x.name ≠ y.name :=
        fun e => ne ((List.cons.inj hx).1.symm.trans (e.trans (List.cons.inj hy).1))
      exact eq.symm.trans ((root_start dis r v diff i eq).trans dis.meet)

/-- By the move formula h' = B(b). If h = B(*) then h' ≠ h,
since b is the bottom head's finishing endpoint and b ≠ *. -/
theorem move_changes_start {n : Place} (dis : Displays F m (w,l)) (r : Regular F)
    (f : Formula F m n (w,l) false (w,l'))
    (root : B F F.root = initial m F.root l) :
    initial n F.root l' ≠ initial m F.root l := by
  obtain ⟨y,t,e,g⟩ := f.gap
  change l = y::t at e
  have aux := dis.aux_perfect r true (by change l ≠ []; rw [e]; simp)
  have ne : F.root ≠ front m F.root l := (aux.paired List.mem_cons_self).1
  have perf := dis.gap_perfect r true
  have edge : (front m F.root l,initial n F.root l') ∈ endpoints F.bottom :=
    List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) g
  have back := perf.get (perf.paired edge).2
  have member : F.root ∈ F.points := aux.support.mem_iff.mp List.mem_cons_self
  have rev : B F (B F F.root) = F.root := (perf.closed member).2.2
  intro same
  rw [root,←same] at rev
  exact ne (rev.symm.trans back)

theorem top_root_clear (dis : Displays F m (w,l)) (r : Regular F) (v : Valid (w,l))
    (win : Win w l l') (end_dis : Distinct (w,l')) (before : Irred (w,l))
    (after : Irred (w,l')) : T F F.root ≠ B F F.root := by
  intro eq
  have heads : Distinct (w,l) := by
    cases win with
    | pos ne | neg ne => exact ⟨_,_,_,_,rfl,rfl,ne⟩
  have old := common_root_partner dis r v heads before eq
  obtain ⟨n,dis',f⟩ := top_formula dis v win end_dis
  have v' : Valid (w,l') := ⟨v.1,v.2.trans win.order⟩
  have new := common_root_partner dis' r v' end_dis after eq
  exact move_changes_start dis r f old (new.symm.trans old)

theorem irred_swap (v : Valid s) (i : Irred s) : Irred s.swap := by
  have len : s.1.length = s.2.length := by simpa [names] using v.2.length_eq
  exact fun k pos le p => i k pos (by rw [len]; exact le) p.symm

theorem root_clear {a : Act} (dis : Displays F m s) (reg : Regular F) (v : Valid s)
    (h : Move s a t) (it : Irred t) : T F F.root ≠ B F F.root := by
  have i := h.irred v it
  have is := irred_swap v i
  have it' := irred_swap (h.valid v) it
  have reg' : Regular F.swap := ⟨reg.bottom,reg.top,reg.shared.symm⟩
  rcases a with ⟨b,ev⟩
  have turn : Turn s b t := h.1
  cases turn with
  | top win ok => exact top_root_clear dis reg v win ok i it
  | bottom win ok =>
    have ok' := ok
    obtain ⟨x,y,u,w,hx,hy,ne⟩ := ok'
    exact Ne.symm (top_root_clear dis.swap reg' ⟨v.2.nodup v.1,v.2.symm⟩ win
      ⟨y,x,w,u,hy,hx,ne.symm⟩ is it')

theorem path_root_clear {a : Act} {as : List Act} (dis : Displays F m s)
    (reg : Regular F) (v : Valid s) (p : Path s (a::as) t)
    (i : Irred t) : T F F.root ≠ B F F.root := by
  cases p with
  | cons m q => exact root_clear dis reg v m (q.irred (m.valid v) i)

end Qwe.Rauzy.Diagram
