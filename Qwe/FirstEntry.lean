import Qwe.Record
import Qwe.Active

/-! Reducing Lemma 21 to a first entrance into the initial positive
component. Recording the loser of an R move includes the possibility
that this very move produces the first entrance. -/
namespace Qwe.Rauzy

variable {P : State → Prop} {s t : State} {L : List Nat} {a : Act} {as : List Act}

private theorem avoid_heads (m : Move s a t) (v : Valid s) (away : Away s L)
    (ok : AllPositive s L) (x : Nat) (mem : x ∈ L) :
    x ≠ a.2.winner ∧ x ≠ a.2.loser := by
  have no := fun eq => away x mem (m.active_head v eq (ok x mem))
  exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

theorem History.positive (h : History P s L) (v : ∀ z, P z → Valid z) : AllPositive s L := by
  induction h with
  | nil => intro x hx; contradiction
  | @snoc s t L a old away m _ ih =>
    intro x mem
    have hv := v _ old.last
    have prev (hx : x ∈ L) : Negative.negative (forget t) x = false :=
      ((m.forget hv).untouched (avoid_heads m hv away ih x hx).2).trans (ih x hx)
    unfold record at mem
    split at mem
    next r =>
      rcases List.mem_cons.mp mem with rfl|hx
      · exact (m.forget hv).turns_positive r
      · exact prev hx
    next => exact prev mem

theorem History.away (h : History P s L) (v : ∀ z, P z → Valid z) (no : ¬ Encounter P) :
    Away s L := by
  cases h with
  | nil => intro _ mem; contradiction
  | @snoc s t L a hist away m pt =>
    intro x mem active
    have bad : a.2.negWin = true := by
      cases eq : a.2.negWin
      · have old : x ∈ L := by simpa [record,Negative.Event.isR,eq] using mem
        exact False.elim (away x old ((m.active (v s hist.last) eq x).mp active))
      · rfl
    exact no ⟨s,_,L,a,x,hist,away,hist.positive v,m,pt,bad,mem,active⟩

theorem History.nodup (h : History P s L) (v : ∀ z, P z → Valid z) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | snoc old away m _ ih =>
    unfold record
    split
    · exact List.nodup_cons.mpr ⟨fun mem =>
        (avoid_heads m (v _ old.last) away (old.positive v) _ mem).2 rfl,ih⟩
    · exact ih

namespace Return

def row (s : State) (d : Bool) := if d then names s.2 else names s.1
def head (s : State) (d : Bool) := (row s d).headD 0

private theorem head_active (v : Proper t) (d : Bool)
    (h : Negative.negative (forget t) (head t d) = false) : Active t (head t d) := by
  obtain ⟨x,y,u,w,hx,hy,_⟩ := v.2.1
  change names t.1 = x::u at hx
  change names t.2 = y::w at hy
  apply headMember _ (by simp [posName,h])
  cases d
  · exact .inl (by simp [head,row,hx])
  · exact .inr (by simp [head,row,hy])

private theorem terminal (p : Along P s as t) (v : ∀ z, P z → Valid z)
    (no : ¬ Encounter P) (hist : History P s L) :
    ∀ x, x ∈ L ∨ x ∈ Negative.rLosers (as.map Prod.snd) → Negative.negative (forget t) x = false ∧ ¬Active t x := by
  induction p generalizing L with
  | nil =>
    intro x h
    have m : x ∈ L := by simpa [Negative.rLosers] using h
    exact ⟨hist.positive v _ m,hist.away v no _ m⟩
  | @cons s t u a as src m tail ih =>
    intro x h
    apply ih (.snoc hist (hist.away v no) m tail.start)
    rcases h with mem|h
    · exact .inl (record_old mem _)
    cases eq : a.2.isR with
    | false => exact .inr (by simpa [Negative.rLosers,eq] using h)
    | true =>
      simp [Negative.rLosers,eq] at h
      rcases h with rfl|h
      · exact .inl (record_fresh eq)
      · exact .inr (by simpa [Negative.rLosers] using h)

theorem final_heads (p : Along P s as t) (v : ∀ z, P z → Proper z) (no : ¬ Encounter P) :
    ∀ x ∈ Negative.rLosers (as.map Prod.snd), ¬Active t x ∧ ∀ d, x ≠ head t d := by
  intro x m
  obtain ⟨pos,away⟩ := terminal p (fun z h => (v z h).1) no (.nil p.start) x (.inr m)
  refine ⟨away,?_⟩
  rintro d rfl
  exact away (head_active (v t p.last) d pos)
end Return

/-- Stop immediately before the specified event. Both heads of the
terminal state of the prefix are exactly the two names in that event. -/
private theorem prefix_event {e : Negative.Event}
    (p : Along P s as t) (mem : e ∈ as.map Prod.snd) :
    ∃ u w b pre, Along P s pre u ∧ Move u b w ∧ b.2 = e := by
  induction p with
  | nil => contradiction
  | @cons s t u a as src m _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨s,t,a,[],.nil src,m,rfl⟩
    obtain ⟨x,y,b,pre,q,n,he⟩ := ih later
    exact ⟨x,y,b,a::pre,.cons src m q,n,he⟩

/-- §11.4. Apply the terminal-head conclusion to the prefix before
each later event. In particular a recorded loser cannot lose again. -/
theorem noReturn_of_noEncounter (p : Along P s as t) (v : ∀ z, P z → Proper z)
    (no : ¬ Encounter P) : Negative.NoReturn (as.map Prod.snd) := by
  induction p with
  | nil => trivial
  | @cons s t u a as src m tail ih =>
    rw [List.map_cons,Negative.NoReturn]
    refine ⟨?_,ih⟩
    intro r e mem
    obtain ⟨x,y,b,pre,q,n,rfl⟩ := prefix_event tail mem
    have miss := (Return.final_heads (.cons src m q) v no a.2.loser
      (by simp [Negative.rLosers,r])).2
    rw [n.2]
    cases b.1
    · exact ⟨miss false,miss true⟩
    · exact ⟨miss true,miss false⟩

namespace Geometry

def Exterior (G : Geometry) (root u : State) :=
  Region root u ∧ ¬conditionA u ∧ ¬G.X u ∧ ¬G.Y u

def ExcludeEntry (G : Geometry) :=
  ∀ {root : State}, Start root → 6 ≤ G.mu root → ¬ Encounter (G.Exterior root)

theorem noReturn {G : Geometry} (h : G.ExcludeEntry) : G.NoReturn := by
  intro root s t as good high p
  exact noReturn_of_noEncounter p (fun _ z => z.1.1) (h good high)

end Geometry
end Qwe.Rauzy
