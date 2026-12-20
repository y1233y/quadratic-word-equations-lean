"""Emit small kernel-checked blocks and prove that they cover the original lists."""
def certificate(*, proof, rows, paths, path_type, test, size, width=8, rewrite=None, tuple_path=False):
    block = f"""-- Each block is checked separately, then joined by induction on its length.
set_option Elab.async false
private theorem joinBlocks {{ps : List Local.Row}} {{rs : List {path_type}}} (n : Nat)
    (left : {test} (ps.take n) (rs.take n) = true)
    (right : {test} (ps.drop n) (rs.drop n) = true) : {test} ps rs = true := by
  induction n generalizing ps rs with
  | zero => exact right
  | succ n ih =>
"""
    if tuple_path:
        block += """    cases ps with
    | nil =>
      cases rs with
      | nil => rfl
      | cons z zs => obtain ⟨_,_,_,_,_⟩ := z; contradiction
    | cons x xs =>
      cases rs with
      | nil => contradiction
      | cons z zs =>
        obtain ⟨a,b,i,j,k⟩ := z
        simp only [List.take_succ_cons,List.drop_succ_cons,testSixAll,Bool.and_eq_true] at left right ⊢
        exact ⟨left.1,ih left.2 right⟩
"""
    else:
        block += """    cases ps <;> cases rs <;> simp only [List.take_succ_cons,List.take_nil,
      List.drop_succ_cons,List.drop_nil,table,Bool.and_eq_true] at left right ⊢
    · contradiction
    · contradiction
    · exact ⟨left.1,ih left.2 right⟩
"""
    block += '\n'
    for i in range(0, size, width):
        block += f"""private theorem block{i} : {test} (({rows}.drop {i}).take {width})
    (({paths}.drop {i}).take {width}) = true := by decide +kernel
"""
    block += '\n' + proof + ' := by\n'
    if rewrite:
        block += f'  rw [{rewrite}]\n'
    for i in range(0, size, width):
        block += f'  refine joinBlocks {width} block{i} ?_\n'
    return block + '  rfl'
