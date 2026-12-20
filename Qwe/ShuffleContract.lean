import Qwe.ShuffleBatch

/-! Recover a contracted top move and its marker lists after a complete interval.
Irreducibility of the expanded endpoint excludes a contracted pair with equal heads. -/
namespace Qwe.Rauzy.Shuffle
open Chains
open Markers (Lists Dart Batch)
namespace Board
variable (c : Board) (top bottom : Nat → Signed.Row) {A : Lists}
  {bs : List Bool} {d r : Links}

theorem batch (h : Plan (seq top bottom A c.x) (seq top bottom A c.y) bs false d r) :
    ∃ B, Batch c.input (Shuffle.step c.input false) A B ∧
      Agree (cards top bottom B) c.x r ∧ Agree (cards top bottom B) c.y d ∧
      c.Unchanged (cards top bottom A) (cards top bottom B) := by
  have dart : Dart c.input (Shuffle.step c.input false) c.x.name c.x.sign c.y.name c.y.sign :=
    ⟨c.x,c.y,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have src : Fits top bottom (seq top bottom A c.x) (orient c.x.sign (A c.x.name)) :=
    readings top bottom A c.x
  have dst : Fits top bottom (seq top bottom A c.y) (orient c.y.sign (A c.y.name)) :=
    readings top bottom A c.y
  generalize seq top bottom A c.x = p at h src
  generalize seq top bottom A c.y = q at h dst
  cases h with
  | top m =>
    obtain ⟨B,w,plan,win,eq,lose,same⟩ := m.batch (pref := []) dart c.diff src rfl dst
    rw [List.nil_append] at eq
    refine ⟨B,⟨_,plan⟩,?_,?_,?_⟩
    · intro b; exact (win b).trans (readings top bottom B c.x b).symm
    · intro b
      have z := readings top bottom B c.y b
      rw [eq] at z
      exact (lose b).trans z.symm
    · intro i j k; simp [cards, Distribution.deck,same i j k]

theorem of_distinct {s : State} (v : Valid s) (d : Distinct s) :
    ∃ c : Board, s = c.input := by
  obtain ⟨i,j,p,q,h,g,diff⟩ := d
  change names s.1 = _ at h
  change names s.2 = _ at g
  rcases s with ⟨_|⟨x,u⟩,_|⟨y,w⟩⟩
  · cases h
  · cases h
  · cases g
  have ne : x.name ≠ y.name :=
    fun z => diff ((List.cons.inj h).1.symm.trans (z.trans (List.cons.inj g).1))
  obtain ⟨l,r,ny,gy,eh⟩ := cut ne v
  obtain ⟨m,n,nx,gx,eg⟩ := cut (u := w) (w := u) ne.symm ⟨v.2.nodup v.1,v.2.symm⟩
  exact ⟨⟨x,y,nx,ny,gx,gy,l,r,m,n,ne⟩,by simp [input,eh,eg]⟩

theorem win : Win c.input.1 c.input.2 c.output.2 := by
  cases e : c.nx
  · simp [input,output,e,replace]
    exact .pos c.diff
  · simp [input,output,e,replace]
    exact .neg c.diff

theorem move (ir : Irred c.output) : Move c.input (Shuffle.step c.input false) c.output := by
  have ne : c.output.2 ≠ [] := by
    have eq := c.win.order.length_eq
    intro h
    change (names c.input.2).length = (names c.output.2).length at eq
    rw [h] at eq
    simp [names,input] at eq
  obtain ⟨y,w,hy⟩ := List.exists_cons_of_ne_nil ne
  have diff : c.x.name ≠ y.name := by
    intro eq
    apply ir 1 (by decide) (by simp [output,input]; omega)
    rw [hy]
    simp [output,input,names,eq]
  exact ⟨.top c.win ⟨_,_,_,names w,rfl,congrArg names hy,diff⟩,rfl⟩

end Board
end Qwe.Rauzy.Shuffle
