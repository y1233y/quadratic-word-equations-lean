import Qwe.InducedPivot

namespace Qwe.Rauzy.Return.Induced

set_option maxHeartbeats 1500000

theorem to_last (x a t y b c u v : Key) (o : Option Key) (ps rs : Pairs) :
    Run (4*(rs.length+1)) (phase x a t y b c o ps (rs ++ [(u,v)]))
       (phase x a t y u v o (ps ++ (b,c)::rs) []) := by
  induction rs generalizing b c ps with
  | nil => exact advance x a t y b c u v o ps []
  | cons de rs ih =>
    obtain ⟨d,e⟩ := de
    have p := advance x a t y b c d e o ps (rs ++ [(u,v)])
    have q := ih d e (ps ++ [(b,c)])
    refine Run.mono (k := 4 + 4*(rs.length+1)) ?_ (by simp; omega)
    simpa using p.trans q

theorem before_pivot (x a t y b c : Key) (o : Option Key) (ps : Pairs) :
    Run (4*ps.length+7) (start x a t y o (ps ++ [(b,c)])) (pivot x a t y b c o ps) := by
  have r := to_pivot x a t y b c o ps
  cases ps with
  | nil => exact (begin_phase x a t y b c o []).trans r
  | cons de ps =>
    obtain ⟨d,e⟩ := de
    have p := begin_phase x a t y d e o (ps ++ [(b,c)])
    have q := to_last x a t y d e b c o [] ps
    exact ((p.trans q).trans r).mono (by simp; omega)

theorem back_to_start (x a t y b c : Key) (o : Option Key) (ps : Pairs) :
    Run (8*ps.length+35) (pivot x a t y b c o ps) (start x a t y o (ps ++ [(b,c)])) := by
  have first := after_pivot x a t y b c o ps
  have second := before_pivot (turnKey y x) (swapKey b a) t (turnKey x y) (swapKey a b) c o ps
  have third := after_pivot (turnKey y x) (swapKey b a) t (turnKey x y) (swapKey a b) c o ps
  have r := (first.trans second).trans third
  have e : revStart (turnKey y x) (swapKey b a) t (turnKey x y) (swapKey a b) c o ps =
      start x a t y o (ps ++ [(b,c)]) := by
    simp [revStart,turnKey,swapKey]
  rw [e] at r
  exact r.mono (by omega)

theorem D_len (ps : Pairs) : (D ps).length = 2 * ps.length := by
  induction ps <;> simp [D, *] <;> omega

theorem solution_snoc (x a t y b c : Key) (o : Option Key) (ps : Pairs)
    (v : Valid (start x a t y o (ps ++ [(b,c)]))) :
    let s := start x a t y o (ps ++ [(b,c)])
    ∃ z, VisibleP z ∧ Cost (6*s.1.length) s z ∧ Cost (6*s.1.length) z s := by
  let s := start x a t y o (ps ++ [(b,c)])
  have ds : Distinct s := by
    refine ⟨_,_,_,_,rfl,rfl,?_⟩
    intro eq
    apply (List.nodup_cons.mp v.1).1
    change x.n = y.n at eq
    simp [Key.U,eq]
  have vb := (before_pivot x a t y b c o ps v).1
  have after := back_to_start x a t y b c o ps
  have dz := ((after vb).2 ds).1
  have n : 2*ps.length + 6 ≤ s.1.length := by
    simp [s,start,D_len]
    omega
  unfold s at n
  exact ⟨_,visible_center _ _ _ _ _ _ _ _ _ vb,
    ((before_pivot x a t y b c o ps).cost v dz).mono (by omega),
    (after.cost vb ds).mono (by omega)⟩

theorem solution : Solution 6 := by
  intro x a t y b c o ps
  generalize he : (b,c)::ps = rs
  have ne : rs ≠ [] := by simp [←he]
  clear he
  induction rs using pairsSnoc with
  | nil => exact False.elim (ne rfl)
  | snoc u v rs _ => exact solution_snoc x a t y u v o rs

end Qwe.Rauzy.Return.Induced
