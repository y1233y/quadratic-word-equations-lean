import Qwe.SignedShape

/-!
# Following a solution (§5.1)

Empty images are erased first. Leading occurrences of one variable,
even with opposite signs, have images of equal length and admit a common
erasure. Otherwise an extension consumes a nonempty losing prefix.
-/
namespace Qwe.Signed

@[simp] theorem read_const (h : Assignment) (a : Nat) (b : Bool) :
    read h (.con a,b) = [(a,b)] := by cases b <;> rfl

@[simp] theorem read_var_len (h : Assignment) (x : Nat) (b : Bool) :
    (read h (.var x,b)).length = (h x).length := by
  cases b <;> simp [read]

private theorem reassign {h k : Assignment} {σ : Substitution} {s : Sys}
    (eq : back σ k = h) (sol : Solves h s) :
    Solves k (replaceSys σ s) ∧ H k (replaceSys σ s) = H h s := by
  subst h
  constructor
  · intro e he
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp he
    have q := sol f m
    rw [expand_back,expand_back] at q
    exact q
  · simp [H,replaceSys,List.map_map,Function.comp_def,expand_back]

/-- The residual word determines the new *unsigned* value of the variable
    name, by applying the involution when the winning occurrence is barred. -/
private theorem residual {h : Assignment} {x : Nat} {b : Bool} {y : Token}
    (hy : y.1 ≠ .var x) {w : List Letter}
    (eq : read h (.var x,b) = read h y ++ w) :
    ∃ k, back (prepend x b [y]) k = h ∧ read k y = read h y := by
  let k : Assignment := fun i => if i = x then (if b then bar w else w) else h i
  have ky : read k y = read h y := by
    rcases y with ⟨a | a,d⟩
    · have ne : a ≠ x := fun e => hy (congrArg Sym.var e)
      simp [read,k,ne]
    · rfl
  refine ⟨k,?_,ky⟩
  funext i
  by_cases ix : i = x
  · subst i
    have kx : read k (.var x,b) = w := by cases b <;> simp [read,k]
    have aux : expand k ([y] ++ [(.var x,b)]) = read h (.var x,b) := by
      rw [eq,← ky]
      simp [kx]
    simp only [back,prepend,↓reduceIte]
    cases b with
    | false => exact aux
    | true =>
      change expand k (bar ([y] ++ [(.var x,true)])) = _
      rw [expand_bar,aux]
      simp [read]
  · simp [back,prepend,ix,read,k]

def Progress (h : Assignment) (e : Row × Row) (s : Sys) : Prop :=
  ∃ (f : Row × Row) (t : Sys) (k : Assignment),
    Move e s f t ∧ Solves k (f::t) ∧
    (H k (f::t) < H h (e::s) ∨
      (H k (f::t) = H h (e::s) ∧ size (f::t) < size (e::s)))

namespace Progress

variable {h : Assignment} {s : Sys} {u v : Row} {x : Nat} {b d : Bool} {y : Token}

theorem flip {e : Row × Row} (p : Progress h e s) (sol : Solves h (e::s)) :
    Progress h e.swap (flipAll s) := by
  obtain ⟨f,t,k,m,hk,dec⟩ := p
  refine ⟨f.swap,flipAll t,k,m.flip,hk.flip,?_⟩
  rw [← flip_cons,← flip_cons,hk.H_flip,sol.H_flip,flip_size,flip_size]
  exact dec

theorem other (sol : Solves h ((u,v)::s)) (p : Progress h (v,u) (flipAll s)) :
    Progress h (u,v) s := by
  simpa using p.flip sol.flip

theorem erase (sol : Solves h (((.var x,b)::u,v)::s)) (nil : h x = []) :
    Progress h ((.var x,b)::u,v) s := by
  have eq : back (remove x) h = h := by
    funext i
    by_cases ix : i = x
    · subst i; simp [back,remove,nil]
    · simp [back,remove,ix,read]
  obtain ⟨hs,hh⟩ := reassign eq sol
  simp only [replaceSys_cons,replace_cons,remove_token,↓reduceIte,List.nil_append] at hs hh
  refine ⟨_,_,_,.erase,hs,.inr ⟨hh,?_⟩⟩
  have l := erase_len x u
  have r := erase_len x v
  have total := erase_size x s
  simp only [size_cons,span,List.length_cons]
  omega

theorem erase_head {a : Token} (sol : Solves h ((a::u,v)::s)) (nil : read h a = []) :
    Progress h (a::u,v) s := by
  rcases a with ⟨x | x,d⟩
  · have le := congrArg List.length nil
    rw [read_var_len,List.length_nil] at le
    exact erase sol (List.eq_nil_of_length_eq_zero le)
  · simp at nil

theorem same_name (sol : Solves h (((.var x,b)::u,(.var x,d)::v)::s))
    (bal : Balanced (((.var x,b)::u,(.var x,d)::v)::s)) :
    Progress h ((.var x,b)::u,(.var x,d)::v) s := by
  obtain ⟨hu,ls,other⟩ := winner_bounds bal
  simp only [count_cons,bit,↓reduceIte] at other
  have hv : count x v = 0 := by omega
  have free := free_of_zero ls (show R x s = 0 by omega)
  obtain ⟨eq,rest⟩ := solves_cons.mp sol
  rw [expand_cons,expand_cons] at eq
  have tail := (List.append_inj eq (by simp)).2
  have m : Move ((.var x,b)::u,(.var x,d)::v) s
      (replaceRow (remove x) u,replaceRow (remove x) ((.var x,d)::v))
      (replaceSys (remove x) s) := .erase
  rw [remove_free ((zero_iff_free _ _).mp hu),remove_free_sys free,replace_cons,
      remove_token,ite_eq_left rfl,List.nil_append,remove_free ((zero_iff_free _ _).mp hv)] at m
  refine ⟨(u,v),s,h,m,solves_cons.mpr ⟨tail,rest⟩,?_⟩
  simp only [H_cons,expand_cons,List.length_append,size_cons,span,List.length_cons]
  omega

theorem cancel {a : Nat} (sol : Solves h (((.con a,b)::u,(.con a,b)::v)::s)) :
    Progress h ((.con a,b)::u,(.con a,b)::v) s := by
  obtain ⟨eq,rest⟩ := solves_cons.mp sol
  rw [expand_cons,expand_cons] at eq
  refine ⟨_,_,h,.cancel,solves_cons.mpr ⟨List.append_cancel_left eq,rest⟩,.inl ?_⟩
  simp only [H_cons,expand_cons,List.length_append,read_const,List.length_singleton]
  omega

theorem extend (sol : Solves h (((.var x,b)::u,y::v)::s))
    (hy : y.1 ≠ .var x) (ny : read h y ≠ [])
    (le : (read h y).length ≤ (read h (.var x,b)).length) :
    Progress h ((.var x,b)::u,y::v) s := by
  have eq := (solves_cons.mp sol).1
  rw [expand_cons,expand_cons] at eq
  have pref : ∃ w, read h (.var x,b) = read h y ++ w := by
    rcases List.append_eq_append_iff.mp eq with ⟨z,ez,_⟩ | ⟨w,ew,_⟩
    · have len := congrArg List.length ez
      rw [List.length_append] at len
      exact ⟨[],by rw [List.append_nil]; exact (List.append_inj eq (by omega)).1⟩
    · exact ⟨w,ew⟩
  obtain ⟨w,hw⟩ := pref
  obtain ⟨k,bk,ky⟩ := residual hy hw
  obtain ⟨hs,hh⟩ := reassign bk sol
  have yy : replaceToken (prepend x b [y]) y = [y] := by
    have free : Free x [y] := by simpa [Free]
    have r := replace_free free b [y]
    rw [replace_cons] at r
    simpa only [show replaceRow (prepend x b [y]) [] = [] from rfl,List.append_nil] using r
  rw [replaceSys_cons,replace_cons,replace_winner,replace_cons,yy] at hs hh
  simp only [List.cons_append,List.nil_append] at hs hh
  obtain ⟨hsel,rest⟩ := solves_cons.mp hs
  rw [expand_cons,expand_cons (a := y) (b := replaceRow _ v)] at hsel
  refine ⟨_,_,k,.extend hy,solves_cons.mpr ⟨List.append_cancel_left hsel,rest⟩,.inl ?_⟩
  rw [H_cons,expand_cons,List.length_append,ky] at hh
  rw [H_cons]
  have pos := List.length_pos_iff.mpr ny
  omega

end Progress


/-- Progress for every selected nonempty equation, including a single
    empty side, equal names with opposite signs, and empty images. -/
theorem progress {h : Assignment} {s : Sys} {e : Row × Row}
    (bal : Balanced (e::s)) (sol : Solves h (e::s)) (ne : e ≠ ([],[])) :
    Progress h e s := by
  rcases e with ⟨_ | ⟨a,u⟩, _ | ⟨c,v⟩⟩
  · contradiction
  · apply Progress.other sol
    apply Progress.erase_head sol.flip
    have eq := (solves_cons.mp sol).1
    simp at eq; exact eq.1
  · apply Progress.erase_head sol
    have eq := (solves_cons.mp sol).1
    simp at eq; exact eq.1
  · by_cases na : read h a = []
    · exact Progress.erase_head sol na
    by_cases nc : read h c = []
    · exact Progress.other sol (Progress.erase_head sol.flip nc)
    have pa := List.length_pos_iff.mpr na
    have pc := List.length_pos_iff.mpr nc
    rcases a with ⟨x | x,b⟩ <;> rcases c with ⟨y | y,d⟩
    · by_cases eq : y = x
      · subst y; exact Progress.same_name sol bal
      by_cases le : (read h (.var y,d)).length ≤ (read h (.var x,b)).length
      · exact Progress.extend sol (by simp [eq]) nc le
      · exact Progress.other sol (Progress.extend sol.flip (by simp [Ne.symm eq]) na (by omega))
    · exact Progress.extend sol (by simp) nc (by rw [read_const,List.length_singleton]; exact pa)
    · exact Progress.other sol (Progress.extend sol.flip (by simp) na (by rw [read_const,List.length_singleton]; exact pc))
    · have eq := (solves_cons.mp sol).1
      simp at eq
      obtain ⟨⟨rfl,rfl⟩,_⟩ := eq
      exact Progress.cancel sol

end Qwe.Signed
