import Qwe
import Lean

/-! Print the assumptions and fail if any theorem in the Qwe modules
depends on an axiom outside the standard set. Conditional statements
still need their stated mathematical hypotheses. -/

#check Qwe.satOver_iff_accept
#check Qwe.check_spec_over
#check Qwe.checkWithCost_bound
#check Qwe.accepting_bound
#check Qwe.Anchors.every_position
#check Qwe.Recover.terminates
#check Qwe.Recover.recover
#check Qwe.Example.both
#check Qwe.Example.short_recovery
#check Qwe.Signed.restore
#check Qwe.Negative.equation4
#check Qwe.Negative.initial_bound
#check Qwe.Negative.noReturn_bound
#check Qwe.Entry.testCounts
#check Qwe.Entry.entryWitness
#check Qwe.Local.distinctCount
#check Qwe.Local.splitCount
#check Qwe.Local.Template.allSelections
#print Qwe.BoundaryReduction
#print Qwe.Signed.ShortenOne
#print Qwe.CertificateBound
#print Qwe.MatchingConstruction
#check Qwe.lemma5
#check Qwe.lemma5_finite
#check Qwe.certificates_of_shortening
#print Qwe.Rauzy.Proposition11
#print Qwe.Rauzy.DayManea
#print Qwe.Rauzy.Geometry.Obligations
#check Qwe.Rauzy.reduction
#print Qwe.Rauzy.Marked.geometry
#print Qwe.Rauzy.Marked.Claims
#print Qwe.Rauzy.Marked.Contraction
#check Qwe.Rauzy.Marked.invariant
#check Qwe.Rauzy.Marked.lift_visit
#check Qwe.Rauzy.Marked.P_marked
#check Qwe.Rauzy.Marked.small_parallel
#check Qwe.Rauzy.Marked.small_rank
#check Qwe.Rauzy.Marked.contraction
#check Qwe.Rauzy.Marked.lemma17_one
#print axioms Qwe.Rauzy.Marked.small_rank
#print axioms Qwe.Rauzy.Marked.contraction
#print axioms Qwe.Rauzy.Marked.lemma17_one
#check Qwe.Rauzy.Finite.below_four
#check Qwe.Rauzy.Finite.small_source
#check Qwe.Rauzy.Finite.to_four
#check Qwe.Rauzy.Finite.from_filter
#print Qwe.Rauzy.Finite.Found
#print Qwe.Rauzy.Marked.Selection
#print Qwe.Rauzy.Marked.Promotion
#check Qwe.Rauzy.Marked.entry_from_finite
#check Qwe.Rauzy.Marked.main_from_finite
#print axioms Qwe.Rauzy.Finite.small_source
#print axioms Qwe.Rauzy.Finite.to_four
#print axioms Qwe.Rauzy.Finite.from_filter
#print axioms Qwe.Rauzy.Marked.main_from_finite

#print Qwe.Rauzy.Promote.Case5
#print Qwe.Rauzy.Promote.Case6
#print Qwe.Rauzy.Marked.Q
#print Qwe.Rauzy.Marked.seven
#print Qwe.Rauzy.Marked.LargeClaims
#check Qwe.Rauzy.Select.find
#print axioms Qwe.Rauzy.Select.find
#check Qwe.Rauzy.Marked.selection
#print axioms Qwe.Rauzy.Marked.selection
#check Qwe.Rauzy.Marked.entry_four
#print axioms Qwe.Rauzy.Marked.entry_four
#check Qwe.Rauzy.Inversion.span_bound
#print axioms Qwe.Rauzy.Inversion.span_bound
#check Qwe.Rauzy.Inversion.one_cycle
#print axioms Qwe.Rauzy.Inversion.one_cycle
#check Qwe.Rauzy.Inversion.grow_pair
#print axioms Qwe.Rauzy.Inversion.grow_pair
#check Qwe.Rauzy.Promote.Check.row_counts
#print axioms Qwe.Rauzy.Promote.Check.row_counts
#check Qwe.Rauzy.Promote.Check.certificate_counts
#print axioms Qwe.Rauzy.Promote.Check.certificate_counts
#check Qwe.Rauzy.Promote.Check.source_counts
#print axioms Qwe.Rauzy.Promote.Check.source_counts
#check Qwe.Rauzy.Promote.case5
#print axioms Qwe.Rauzy.Promote.case5
#check Qwe.Rauzy.Promote.case6
#print axioms Qwe.Rauzy.Promote.case6
#check Qwe.Rauzy.Promote.tails_lift
#print axioms Qwe.Rauzy.Promote.tails_lift
#check Qwe.Rauzy.Promote.promote
#print axioms Qwe.Rauzy.Promote.promote
#check Qwe.Rauzy.Marked.promotion
#print axioms Qwe.Rauzy.Marked.promotion
#check Qwe.Rauzy.Marked.entry_path
#print axioms Qwe.Rauzy.Marked.entry_path
#check Qwe.Rauzy.Marked.entry
#print axioms Qwe.Rauzy.Marked.entry

#print Qwe.Rauzy.Parity.Common
#check Qwe.Rauzy.Parity.odd_blocks
#print axioms Qwe.Rauzy.Parity.odd_blocks
#check Qwe.Rauzy.Parity.block_rev
#print axioms Qwe.Rauzy.Parity.block_rev
#check Qwe.Rauzy.Parity.common_lift
#print axioms Qwe.Rauzy.Parity.common_lift
#check Qwe.Rauzy.Parity.equal_iff
#print axioms Qwe.Rauzy.Parity.equal_iff
#check Qwe.Rauzy.Projection.Model.parity_iff
#print axioms Qwe.Rauzy.Projection.Model.parity_iff
#check Qwe.Rauzy.Marked.main_large
#print axioms Qwe.Rauzy.Marked.main_large
#check Qwe.Rauzy.Marked.main
#print axioms Qwe.Rauzy.Marked.main
#check Qwe.Signed.lemma12
#check Qwe.Signed.lemma6
#check Qwe.certificates_of_proposition11
#print axioms Qwe.Signed.lemma12
#print axioms Qwe.Rauzy.reduction
#check Qwe.main_from_local
#check Qwe.appendix_from_local
#check Qwe.main_diameter_reduction

#print axioms Qwe.satOver_iff_accept
#print axioms Qwe.Step.control
#print axioms Qwe.check_spec_over
#print axioms Qwe.checkWithCost_bound
#print axioms Qwe.seven_step_example
#print axioms Qwe.Runs.segment_bound
#print axioms Qwe.LeftRun.shorten
#print axioms Qwe.RightRun.shorten
#print axioms Qwe.accepting_bound
#print axioms Qwe.Anchors.minimum_exists
#print axioms Qwe.Anchors.every_position
#print axioms Qwe.Recover.recover
#print axioms Qwe.Example.short_recovery
#print axioms Qwe.lemma5
#print axioms Qwe.lemma5_finite
#print axioms Qwe.certificates_of_shortening
#print axioms Qwe.Signed.Piece.positive
#print axioms Qwe.Signed.Piece.negative
#print axioms Qwe.Signed.restore
#print axioms Qwe.Signed.short_of_schedule
#print axioms Qwe.Negative.equation4
#print axioms Qwe.Negative.initial_bound
#print axioms Qwe.Negative.noReturn_bound
#print axioms Qwe.Entry.entryWitness
#print axioms Qwe.Entry.testCounts
#print axioms Qwe.Local.allPass
#print axioms Qwe.Local.distinctCount
#print axioms Qwe.Local.splitCount
#print axioms Qwe.Local.Template.allSelections
#print axioms Qwe.main_from_local
#print axioms Qwe.appendix_from_local
#print axioms Qwe.main_diameter_reduction

/- Lemma 19(2). Distinguish unconditional results from the local
   deletion hypothesis remaining in the general connection theorem. -/
#print Qwe.Rauzy.Seven.PairOn
#print Qwe.Rauzy.Seven.CommonBase
#print Qwe.Rauzy.Seven.ClearBase
#print Qwe.Rauzy.Seven.Prepared
#print Qwe.Rauzy.Seven.Smaller
#print Qwe.Rauzy.Seven.Deletion
#print Qwe.Rauzy.Seven.RootChoice
#check Qwe.Rauzy.Seven.coverage
#print axioms Qwe.Rauzy.Seven.coverage
#check Qwe.Rauzy.Seven.different
#print axioms Qwe.Rauzy.Seven.different
#check Qwe.Rauzy.Diagram.cycle_rigid
#print axioms Qwe.Rauzy.Diagram.cycle_rigid
#check Qwe.Rauzy.Seven.bases
#print axioms Qwe.Rauzy.Seven.bases
#check Qwe.Rauzy.Seven.on_seven_iff
#print axioms Qwe.Rauzy.Seven.on_seven_iff
#check Qwe.Rauzy.Seven.common_base_iff
#print axioms Qwe.Rauzy.Seven.common_base_iff
#check Qwe.Rauzy.Equivalent.expand
#print axioms Qwe.Rauzy.Equivalent.expand
#check Qwe.Rauzy.Cost.expand
#print axioms Qwe.Rauzy.Cost.expand
#check Qwe.Rauzy.Seven.PairOn.transport
#print axioms Qwe.Rauzy.Seven.PairOn.transport
#check Qwe.Rauzy.Seven.common_seven_iff
#print axioms Qwe.Rauzy.Seven.common_seven_iff
#check Qwe.Rauzy.Seven.fix_root
#print axioms Qwe.Rauzy.Seven.fix_root
#check Qwe.Rauzy.SixDisplays.opposite
#print axioms Qwe.Rauzy.SixDisplays.opposite
#check Qwe.Rauzy.Seven.marked_high
#print axioms Qwe.Rauzy.Seven.marked_high
#check Qwe.Rauzy.Inversion.max_full
#print axioms Qwe.Rauzy.Inversion.max_full
#check Qwe.Rauzy.Inversion.extend_full
#print axioms Qwe.Rauzy.Inversion.extend_full
#check Qwe.Rauzy.Inversion.Full.drop_one
#print axioms Qwe.Rauzy.Inversion.Full.drop_one
#check Qwe.Rauzy.Marked.Projects.mu_le
#print axioms Qwe.Rauzy.Marked.Projects.mu_le
#check Qwe.Rauzy.Marked.Projects.cycle_bounds
#print axioms Qwe.Rauzy.Marked.Projects.cycle_bounds
#check Qwe.Rauzy.Marked.Projects.tree
#print axioms Qwe.Rauzy.Marked.Projects.tree
#check Qwe.Rauzy.Seven.intermediate
#print axioms Qwe.Rauzy.Seven.intermediate
#check Qwe.Rauzy.Seven.open_hidden
#print axioms Qwe.Rauzy.Seven.open_hidden
#check Qwe.Rauzy.Seven.remove_hidden
#print axioms Qwe.Rauzy.Seven.remove_hidden
#check Qwe.Rauzy.Seven.ClearBase.shrink
#print axioms Qwe.Rauzy.Seven.ClearBase.shrink
#check Qwe.Rauzy.Promote.rev_five_short
#print axioms Qwe.Rauzy.Promote.rev_five_short
#check Qwe.Rauzy.Promote.Check.rev_six_audit
#print axioms Qwe.Rauzy.Promote.Check.rev_six_audit
#check Qwe.Rauzy.Promote.rev_six_short
#print axioms Qwe.Rauzy.Promote.rev_six_short
#check Qwe.Rauzy.Seven.prepare
#print axioms Qwe.Rauzy.Seven.prepare
#check Qwe.Rauzy.Path.run_length
#print axioms Qwe.Rauzy.Path.run_length
#check Qwe.Rauzy.Cost.run_length
#print axioms Qwe.Rauzy.Cost.run_length
#check Qwe.Rauzy.Seven.prepare_bounded
#print axioms Qwe.Rauzy.Seven.prepare_bounded
#check Qwe.Rauzy.Seven.contract
#print axioms Qwe.Rauzy.Seven.contract
#check Qwe.Rauzy.Seven.connect_of_deletion
#print axioms Qwe.Rauzy.Seven.connect_of_deletion
#check Qwe.Rauzy.Seven.bounds_of_deletion
#print axioms Qwe.Rauzy.Seven.bounds_of_deletion
#check Qwe.Rauzy.Marked.connect_from_deletion
#print axioms Qwe.Rauzy.Marked.connect_from_deletion
#check Qwe.Rauzy.Marked.main_from_deletion
#print axioms Qwe.Rauzy.Marked.main_from_deletion

/- The tree and the choice of a separating edge in §9.5. -/
#print Qwe.Rauzy.Seven.Joined
#print Qwe.Rauzy.Seven.Hidden
#check Qwe.Rauzy.Seven.hidden_connected
#print axioms Qwe.Rauzy.Seven.hidden_connected
#check Qwe.Rauzy.Seven.Deletion.bridge
#print axioms Qwe.Rauzy.Seven.Deletion.bridge
#check Qwe.Rauzy.Seven.hidden_bridge
#print axioms Qwe.Rauzy.Seven.hidden_bridge
#check Qwe.Rauzy.Seven.separating_pair
#print axioms Qwe.Rauzy.Seven.separating_pair
#check Qwe.Rauzy.Seven.Deletion.lift
#print axioms Qwe.Rauzy.Seven.Deletion.lift
#check Qwe.Rauzy.Seven.project_apart
#print axioms Qwe.Rauzy.Seven.project_apart
#check Qwe.Rauzy.Seven.component_iff
#print axioms Qwe.Rauzy.Seven.component_iff
#check Qwe.Rauzy.Seven.choose_opening
#print axioms Qwe.Rauzy.Seven.choose_opening

/- The choice of parity once the two six-name diagrams are restored. -/
#check Qwe.Rauzy.Seven.PairOn.one
#print axioms Qwe.Rauzy.Seven.PairOn.one
#check Qwe.Rauzy.Seven.restore_base
#print axioms Qwe.Rauzy.Seven.restore_base
#check Qwe.Rauzy.SixDisplays.restored_opposite
#print axioms Qwe.Rauzy.SixDisplays.restored_opposite
#check Qwe.Rauzy.SixDisplays.choose
#print axioms Qwe.Rauzy.SixDisplays.choose
#check Qwe.Rauzy.SixDisplays.choose_lift
#print axioms Qwe.Rauzy.SixDisplays.choose_lift

/- Lemma 19(2) and Proposition 27. In particular, inspect the types of
   Seven.deletion, Seven.bounds, and the two statements on fixed points. -/
#print Qwe.Rauzy.Seven.PairOn
#print Qwe.Rauzy.Seven.AtPair
#print Qwe.Rauzy.Seven.Arrange
#print Qwe.Rauzy.Seven.runConstant
#print Qwe.Rauzy.Seven.PointPath
#check Qwe.Rauzy.Seven.Fuse.same_pair
#print axioms Qwe.Rauzy.Seven.Fuse.same_pair
#check Qwe.Rauzy.Seven.Together.iff
#print axioms Qwe.Rauzy.Seven.Together.iff
#check Qwe.Rauzy.Seven.AtPair.smaller
#print axioms Qwe.Rauzy.Seven.AtPair.smaller
#check Qwe.Rauzy.EightPairs.connected_all
#print axioms Qwe.Rauzy.EightPairs.connected_all
#check Qwe.Rauzy.EightPairs.number_six
#print axioms Qwe.Rauzy.EightPairs.number_six
#check Qwe.Rauzy.EightPairs.number_eight_candidate
#print axioms Qwe.Rauzy.EightPairs.number_eight_candidate
#check Qwe.Rauzy.EightPairs.enumerate_eight
#print axioms Qwe.Rauzy.EightPairs.enumerate_eight
#check Qwe.Rauzy.EightPairs.Coordinates.bridge
#print axioms Qwe.Rauzy.EightPairs.Coordinates.bridge
#check Qwe.Rauzy.EightPairs.Coordinates.exchange
#print axioms Qwe.Rauzy.EightPairs.Coordinates.exchange
#check Qwe.Rauzy.Seven.on_eight_iff
#print axioms Qwe.Rauzy.Seven.on_eight_iff
#check Qwe.Rauzy.Seven.eight_bounds
#print axioms Qwe.Rauzy.Seven.eight_bounds
#check Qwe.Rauzy.Seven.swap_projected
#print axioms Qwe.Rauzy.Seven.swap_projected
#check Qwe.Rauzy.Seven.Hidden.exchange
#print axioms Qwe.Rauzy.Seven.Hidden.exchange
#check Qwe.Rauzy.Seven.PairOn.mu_eq
#print axioms Qwe.Rauzy.Seven.PairOn.mu_eq
#check Qwe.Rauzy.Seven.across_tree
#print axioms Qwe.Rauzy.Seven.across_tree
#check Qwe.Rauzy.Seven.delete_tree
#print axioms Qwe.Rauzy.Seven.delete_tree
#check Qwe.Rauzy.Seven.mu_six_bounds
#print axioms Qwe.Rauzy.Seven.mu_six_bounds
#check Qwe.Rauzy.Seven.no_double
#print axioms Qwe.Rauzy.Seven.no_double
#check Qwe.Rauzy.Seven.either_end
#print axioms Qwe.Rauzy.Seven.either_end
#check Qwe.Rauzy.Seven.fix_short
#print axioms Qwe.Rauzy.Seven.fix_short
#check Qwe.Rauzy.Seven.both_ends
#print axioms Qwe.Rauzy.Seven.both_ends
#check Qwe.Rauzy.Seven.move_root
#print axioms Qwe.Rauzy.Seven.move_root
#check Qwe.Rauzy.Seven.root_clear
#print axioms Qwe.Rauzy.Seven.root_clear
#check Qwe.Rauzy.Seven.root_rank
#print axioms Qwe.Rauzy.Seven.root_rank
#check Qwe.Rauzy.Seven.fix_long
#print axioms Qwe.Rauzy.Seven.fix_long
#check Qwe.Rauzy.Seven.delete_high
#print axioms Qwe.Rauzy.Seven.delete_high
#check Qwe.Rauzy.Seven.common_deletion
#print axioms Qwe.Rauzy.Seven.common_deletion
#check Qwe.Rauzy.Seven.deletion
#print axioms Qwe.Rauzy.Seven.deletion
#check Qwe.Rauzy.Seven.lemma19_2
#print axioms Qwe.Rauzy.Seven.lemma19_2
#check Qwe.Rauzy.Seven.bounds
#print axioms Qwe.Rauzy.Seven.bounds
#check Qwe.Rauzy.Seven.bounds_on_points
#print axioms Qwe.Rauzy.Seven.bounds_on_points
#check Qwe.Rauzy.Seven.labelled_points
#print axioms Qwe.Rauzy.Seven.labelled_points
#check Qwe.Rauzy.Marked.same_parity
#print axioms Qwe.Rauzy.Marked.same_parity
#check Qwe.Rauzy.Marked.main_after_19
#print axioms Qwe.Rauzy.Marked.main_after_19

#print Qwe.SystemBound
#print Qwe.CertificateBound
#print Qwe.Bit.ValidInput
#print Qwe.Bit.Language
#print Qwe.Hard.X3C
#check Qwe.Rauzy.Plain.dayManea
#print axioms Qwe.Rauzy.Plain.dayManea
#check Qwe.Rauzy.Plain.equal_six
#print axioms Qwe.Rauzy.Plain.equal_six
#check Qwe.Rauzy.onlyS_exact_unconditional
#print axioms Qwe.Rauzy.onlyS_exact_unconditional
#check Qwe.Rauzy.onlyS_six
#print axioms Qwe.Rauzy.onlyS_six
#check Qwe.Rauzy.Return.Induced.solution
#print axioms Qwe.Rauzy.Return.Induced.solution
#check Qwe.Rauzy.Marked.exclude_entry
#print axioms Qwe.Rauzy.Marked.exclude_entry
#check Qwe.Rauzy.Marked.lemma21
#print axioms Qwe.Rauzy.Marked.lemma21
#check Qwe.Rauzy.Marked.lemma21_path
#print axioms Qwe.Rauzy.Marked.lemma21_path
#check Qwe.Rauzy.Near.fiveback
#print axioms Qwe.Rauzy.Near.fiveback
#check Qwe.Rauzy.Near.local_test
#print axioms Qwe.Rauzy.Near.local_test
#check Qwe.Rauzy.Near.ordered
#print axioms Qwe.Rauzy.Near.ordered
#check Qwe.Rauzy.Near.clique_of_embedding
#print axioms Qwe.Rauzy.Near.clique_of_embedding
#check Qwe.Rauzy.Near.basis
#print axioms Qwe.Rauzy.Near.basis
#check Qwe.Rauzy.Near.adjust
#print axioms Qwe.Rauzy.Near.adjust
#check Qwe.Rauzy.Near.collection
#print axioms Qwe.Rauzy.Near.collection
#check Qwe.Rauzy.Near.wide_proposition11
#print axioms Qwe.Rauzy.Near.wide_proposition11
#check Qwe.Rauzy.Near.navigate
#print axioms Qwe.Rauzy.Near.navigate
#check Qwe.Rauzy.Near.anchor_pool
#print axioms Qwe.Rauzy.Near.anchor_pool
#check Qwe.Rauzy.Near.uniform
#print axioms Qwe.Rauzy.Near.uniform
#check Qwe.Rauzy.Near.frame_rank
#print axioms Qwe.Rauzy.Near.frame_rank
#check Qwe.Rauzy.Marked.lemma20_frame
#print axioms Qwe.Rauzy.Marked.lemma20_frame
#check Qwe.Rauzy.Marked.linear_pool
#print axioms Qwe.Rauzy.Marked.linear_pool
#check Qwe.Rauzy.Marked.lemma20
#print axioms Qwe.Rauzy.Marked.lemma20
#check Qwe.Rauzy.Marked.complete
#print axioms Qwe.Rauzy.Marked.complete
#check Qwe.Rauzy.proposition11
#print axioms Qwe.Rauzy.proposition11
#check Qwe.signed_bound
#print axioms Qwe.signed_bound
#check Qwe.system_bound
#print axioms Qwe.system_bound
#check Qwe.accepting_path_bound
#print axioms Qwe.accepting_path_bound
#check Qwe.certificate_bound
#print axioms Qwe.certificate_bound
#check Qwe.Bit.machine_iff
#print axioms Qwe.Bit.machine_iff
#check Qwe.Bit.machine_sound
#print axioms Qwe.Bit.machine_sound
#check Qwe.Bit.verification
#print axioms Qwe.Bit.verification
#check Qwe.Bit.polynomial_verifier
#print axioms Qwe.Bit.polynomial_verifier
#check Qwe.Bit.polynomial_witness
#print axioms Qwe.Bit.polynomial_witness
#check Qwe.Hard.partition_iff
#print axioms Qwe.Hard.partition_iff
#check Qwe.Hard.size_eq
#print axioms Qwe.Hard.size_eq
#check Qwe.Hard.reduction_iff
#print axioms Qwe.Hard.reduction_iff
#check Qwe.Hard.bit_reduction
#print axioms Qwe.Hard.bit_reduction
#check Qwe.Hard.Example.yes_accepted
#print axioms Qwe.Hard.Example.yes_accepted
#check Qwe.Hard.Example.no_rejected
#print axioms Qwe.Hard.Example.no_rejected
#check Qwe.Bit.verified_bounds
#print axioms Qwe.Bit.verified_bounds

#print Qwe.AcceptBound
#print Qwe.DiameterBound
#print Qwe.SegmentBound
#check Qwe.Endpoint.carry
#print axioms Qwe.Endpoint.carry
#check Qwe.Endpoint.system_iff
#print axioms Qwe.Endpoint.system_iff
#check Qwe.Endpoint.system_quad
#print axioms Qwe.Endpoint.system_quad
#check Qwe.Endpoint.system_size
#print axioms Qwe.Endpoint.system_size
#check Qwe.Endpoint.comparison
#print axioms Qwe.Endpoint.comparison
#check Qwe.Endpoint.guide
#print axioms Qwe.Endpoint.guide
#check Qwe.Endpoint.lemma10
#print axioms Qwe.Endpoint.lemma10
#check Qwe.Endpoint.shrink
#print axioms Qwe.Endpoint.shrink
#check Qwe.Endpoint.Guided.shorten
#print axioms Qwe.Endpoint.Guided.shorten
#check Qwe.Endpoint.lemma8
#print axioms Qwe.Endpoint.lemma8
#check Qwe.theorem1
#print axioms Qwe.theorem1
#check Qwe.segment_path_bound
#print axioms Qwe.segment_path_bound
#check Qwe.diameter_bound
#print axioms Qwe.diameter_bound
#check Qwe.theorem2
#print axioms Qwe.theorem2

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut mods : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Qwe).isPrefixOf name then
      mods := mods + 1
      for info in data.constants do
        if info.isAxiom then
          throwError "Unexpected axiom declaration: {info.name}"
        if info.isTheorem then
          n := n + 1
          for ax in (← Lean.collectAxioms info.name) do
            unless allowed.contains ax do
              throwError "Unexpected axiom {ax} in {info.name}"
  if n == 0 then throwError "No Qwe theorems to audit"
  logInfo m!"Audit passed for {n} theorem declarations (including generated declarations) in {mods} Qwe modules."
