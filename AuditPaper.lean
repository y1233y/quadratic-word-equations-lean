import Qwe
import Lean

/-! Check the actual proof terms. An import or a separately checked
table does not by itself show that a result is used by the main proof. -/
open Lean

private partial def traceProof (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  if let some info := env.checked.get.find? c then
    if let some value := info.value? true then
      for a in value.getUsedConstants do
        traceProof env a

private def required := [
  ``Qwe.Paper.proposition11,
  ``Qwe.Rauzy.Paper.from_diameter,
  ``Qwe.Rauzy.Marked.paper_entry,
  ``Qwe.Rauzy.PaperChord.first_split,
  ``Qwe.Rauzy.PaperEntry.five_table,
  ``Qwe.Rauzy.PaperEntry.six_table,
  ``Qwe.PaperExchange.graph66_check,
  ``Qwe.Rauzy.Seven.paper_reduce_cost,
  ``Qwe.Rauzy.Paper.round,
  ``Qwe.Rauzy.Near.paper_pool,
  ``Qwe.Rauzy.Marked.paper_lemma20,
  ``Qwe.Rauzy.Return.Paper.separated,
  ``Qwe.Rauzy.Marked.paper_exclude_entry]

-- §§4–14. Require the explicit intermediate steps as well as their conclusions.
private def steps := [
  ``Qwe.Dual.Fresh.relabel,
  ``Qwe.Dual.Drawing.decode_track,
  ``Qwe.Dual.layout_size_exact,
  ``Qwe.Signed.Blocks.initial_union,
  ``Qwe.Signed.Blocks.same_order,
  ``Qwe.Rauzy.Select.equal_tails_empty,
  ``Qwe.Rauzy.Select.restrict_prefix,
  ``Qwe.Rauzy.Promote.rev_five_labels,
  ``Qwe.Rauzy.PaperChord.Innermost.both_visits,
  ``Qwe.Rauzy.PaperChord.Innermost.no_cross_interval,
  ``Qwe.Rauzy.Seven.Deletion.one_pair,
  ``Qwe.Rauzy.Seven.Deletion.every_merge,
  ``Qwe.Rauzy.Seven.common_deletion,
  ``Qwe.Rauzy.Seven.Forest.half_sum,
  ``Qwe.Rauzy.Seven.ShortMerge.parameters,
  ``Qwe.Rauzy.Seven.ShortMerge.join,
  ``Qwe.Rauzy.Seven.LiftBound.short,
  ``Qwe.Rauzy.Seven.LiftBound.expand,
  ``Qwe.Rauzy.Seven.Restore.together,
  ``Qwe.Rauzy.Select.small_assignment,
  ``Qwe.Rauzy.Select.inner_connected,
  ``Qwe.Rauzy.PaperChord.FiveTour.of_arm,
  ``Qwe.Rauzy.PaperChord.TailSix.checked,
  ``Qwe.PaperExchange.FiveLift.pair_sound,
  ``Qwe.PaperExchange.FiveLift.same_class,
  ``Qwe.PaperExchange.FiveLift.decompose,
  ``Qwe.PaperExchange.FiveLift.Lifted.paths,
  ``Qwe.Rauzy.Select.outer_shortest,
  ``Qwe.Rauzy.Select.outer_first_three,
  ``Qwe.Rauzy.Select.patches,
  ``Qwe.Rauzy.Return.Solid.one_component,
  ``Qwe.Rauzy.Return.Solid.connected,
  ``Qwe.Rauzy.Return.final_heads,
  ``Qwe.Rauzy.Diagram.common_root_partner,
  ``Qwe.Rauzy.Diagram.move_changes_start,
  ``Qwe.Rauzy.Markers.Network.finish,
  ``Qwe.Rauzy.Markers.Network.permute,
  ``Qwe.Rauzy.Near.View.noncrossing_equivalence,
  ``Qwe.Rauzy.Near.View.class_singleton,
  ``Qwe.Rauzy.Near.root_half_two,
  ``Qwe.Rauzy.PaperEntry.six,
  ``Qwe.Rauzy.Paper.preserve,
  ``Qwe.Rauzy.Seven.root_cut,
  ``Qwe.Rauzy.PaperChord.Inner.cover,
  ``Qwe.Rauzy.PaperChord.Inner.verify,
  ``Qwe.Rauzy.PaperChord.Inner.embed,
  ``Qwe.Signed.Extensions.count,
  ``Qwe.Signed.Completion.paper_amortized,
  ``Qwe.Signed.SideBlock.elementary,
  ``Qwe.Signed.Chunk.cost,
  ``Qwe.Rauzy.Seven.paper_core,
  ``Qwe.Rauzy.EightPairs.Coordinates.exchange,
  ``Qwe.Rauzy.Seven.Fixed.coverage,
  ``Qwe.Rauzy.Seven.Fixed.select,
  ``Qwe.Rauzy.Seven.Fixed.marked,
  ``Qwe.Rauzy.Seven.Fixed.excludes,
  ``Qwe.Rauzy.Seven.Fixed.terminal,
  ``Qwe.Rauzy.Seven.Fixed.branch,
  ``Qwe.Rauzy.Seven.Fixed.Walk.paths,
  ``Qwe.PaperExchange.graph77_forest,
  ``Qwe.PaperExchange.eight_prescribe,
  ``Qwe.Rauzy.EightPairs.Panel.exchange,
  ``Qwe.Rauzy.EightPairs.Panel.reading,
  ``Qwe.Rauzy.EightPairs.Panel.Reading.port,
  ``Qwe.Rauzy.EightPairs.Panel.Reading.parity,
  ``Qwe.Rauzy.EightPairs.Panel.Context.to_root,
  ``Qwe.Rauzy.EightPairs.Panel.Context.join,
  ``Qwe.Rauzy.EightPairs.Panel.Context.initial,
  ``Qwe.Rauzy.EightPairs.Panel.Context.target,
  ``Qwe.Rauzy.EightPairs.Panel.checked2,
  ``Qwe.Rauzy.EightPairs.Panel.checked3,
  ``Qwe.Rauzy.EightPairs.Panel.checked4,
  ``Qwe.Rauzy.EightPairs.Panel.checked5,
  ``Qwe.Rauzy.EightPairs.Panel.checked6,
  ``Qwe.Rauzy.EightPairs.Panel.checked7,
  ``Qwe.Rauzy.EightPairs.Panel.checked8,
  ``Qwe.Rauzy.PaperChord.Junction.Indexed.leg_ok,
  ``Qwe.Rauzy.PaperChord.Junction.Indexed.tour_ok,
  ``Qwe.Rauzy.PaperChord.Junction.Indexed.realize,
  ``Qwe.Rauzy.PaperChord.Junction.Indexed.readPath,
  ``Qwe.Rauzy.Near.Type41.via_component,
  ``Qwe.Rauzy.Diagram.Numbered.path_iff,
  ``Qwe.Rauzy.Seven.bare_cycles,
  ``Qwe.Rauzy.Seven.components_image,
  ``Qwe.Rauzy.Seven.count_classes,
  ``Qwe.Rauzy.Seven.Deletion.lift,
  ``Qwe.Rauzy.Seven.Deletion.count,
  ``Qwe.Rauzy.Seven.Deletion.cycle_bound,
  ``Qwe.Rauzy.Seven.Deletion.bridge,
  ``Qwe.Rauzy.Seven.Deletion.separate,
  ``Qwe.Rauzy.Seven.Deletion.mu_mono,
  ``Qwe.Rauzy.Seven.hidden_connected,
  ``Qwe.Rauzy.Seven.hidden_bridge,
  ``Qwe.Rauzy.Seven.separating_pair,
  ``Qwe.Rauzy.Seven.opened_high,
  ``Qwe.Rauzy.Return.Paper.Groups.delete_empty,
  ``Qwe.Rauzy.Return.Paper.Groups.contract_one,
  ``Qwe.Rauzy.Return.Paper.Groups.parallel_count,
  ``Qwe.Rauzy.Return.Paper.Groups.single_cycles,
  ``Qwe.Rauzy.PaperEntry.guarded,
  ``Qwe.Rauzy.PaperEntry.Split.excludes,
  ``Qwe.Rauzy.PaperEntry.on_cycle,
  ``Qwe.Rauzy.PaperChord.Twisted.project,
  ``Qwe.Rauzy.PaperChord.Twisted.seven,
  ``Qwe.Rauzy.PaperChord.Twisted.embed,
  ``Qwe.Rauzy.PaperChord.trip,
  ``Qwe.Rauzy.PaperChord.Inner.checked,
  ``Qwe.Rauzy.PaperChord.single_chord,
  ``Qwe.Rauzy.PaperChord.first_five,
  ``Qwe.Rauzy.PaperChord.next_six,
  ``Qwe.Rauzy.PaperChord.six_only,
  ``Qwe.Rauzy.PaperChord.remove_tails,
  ``Qwe.Rauzy.Near.HasFive.projection,
  ``Qwe.Rauzy.Near.cycle_round,
  ``Qwe.Rauzy.Near.swap_selected,
  ``Qwe.Rauzy.Near.fivePattern_of_cycle,
  ``Qwe.Rauzy.Near.fiveTable,
  ``Qwe.Rauzy.PaperChord.opposite_sides,
  ``Qwe.Rauzy.PaperChord.Innermost.choose,
  ``Qwe.Rauzy.PaperChord.forbidden,
  ``Qwe.Rauzy.PaperChord.crossing_info,
  ``Qwe.Rauzy.Near.triple_forbidden,
  ``Qwe.Rauzy.Near.TripleCheck.verified,
  ``Qwe.Rauzy.Near.TripleCheck.second,
  ``Qwe.Rauzy.Near.TripleCheck.incoming,
  ``Qwe.Rauzy.Near.TripleCheck.lift,
  ``Qwe.Rauzy.CycleWalk.one,
  ``Qwe.Rauzy.CycleWalk.test_one,
  ``Qwe.Rauzy.Paper.literal_of_equiv,
  ``Qwe.Rauzy.Paper.literal_return,
  ``Qwe.Rauzy.Paper.lift_visit,
  ``Qwe.Rauzy.Seven.Endpoint.endpoint_lemma,
  ``Qwe.Rauzy.Seven.Endpoint.either_one,
  ``Qwe.Rauzy.Seven.Endpoint.free_one,
  ``Qwe.Rauzy.Seven.Endpoint.prescribed_two,
  ``Qwe.Rauzy.Seven.Endpoint.Walk.cost,
  ``Qwe.Rauzy.Return.Induced.gap_rule,
  ``Qwe.Rauzy.Return.Induced.reverse_along,
  ``Qwe.PaperExchange.type41_all,
  ``Qwe.Rauzy.Near.Type41.transfer,
  ``Qwe.Rauzy.Near.Type41.exchange,
  ``Qwe.Rauzy.Near.Five.exchange_of_table,
  ``Qwe.Dual.Pre.letter_paths,
  ``Qwe.Dual.Pre.singleton_bound,
  ``Qwe.Dual.Pre.added_constants,
  ``Qwe.Signed.Blocks.contiguous_both,
  ``Qwe.Signed.Blocks.last_iff,
  ``Qwe.Signed.Blocks.potential_eq,
  ``Qwe.Signed.Blocks.deletion,
  ``Qwe.Signed.Blocks.increase,
  ``Qwe.Signed.Series.sum_cost,
  ``Qwe.Signed.Series.bounded,
  ``Qwe.Signed.paper_lemma12,
  ``Qwe.Signed.paper_balanced,
  ``Qwe.Rauzy.Path.splitFirst,
  ``Qwe.Rauzy.SameFirst.budget,
  ``Qwe.Rauzy.Alternating.interleaving,
  ``Qwe.Rauzy.Alternating.block,
  ``Qwe.Rauzy.Alternating.pair,
  ``Qwe.Rauzy.Alternating.reverse_pair,
  ``Qwe.Rauzy.Win.interleaved,
  ``Qwe.Rauzy.Paper.automorphism_order,
  ``Qwe.Rauzy.Paper.commutes,
  ``Qwe.Rauzy.Paper.laps_valid,
  ``Qwe.Rauzy.Paper.round_valid,
  ``Qwe.Rauzy.Paper.projection_lap,
  ``Qwe.Rauzy.Seven.Tail.project,
  ``Qwe.Rauzy.Seven.Tail.safe,
  ``Qwe.Rauzy.Seven.Tail.choose_pair,
  ``Qwe.Rauzy.Seven.Tail.exchange,
  ``Qwe.Rauzy.Seven.Tail.decrease,
  ``Qwe.Rauzy.Seven.Tail.clear,
  ``Qwe.Rauzy.Seven.Tail.prepare,
  ``Qwe.Rauzy.Seven.Tail.link,
  ``Qwe.Rauzy.EightPairs.enumerate_cut_arm,
  ``Qwe.Rauzy.EightPairs.opened_cycles,
  ``Qwe.Rauzy.EightPairs.root_neighbors,
  ``Qwe.Rauzy.EightPairs.Coordinates.restored,
  ``Qwe.Rauzy.EightPairs.Coordinates.restored_irred,
  ``Qwe.Rauzy.irred_iff_connected,
  ``Qwe.Rauzy.Shuffle.Interval.bound,
  ``Qwe.Rauzy.Marked.Cuts.Code.interval_bound,
  ``Qwe.Rauzy.Near.Transfers.expand_cost,
  ``Qwe.Rauzy.Return.Induced.Run.measured,
  ``Qwe.Signed.Pieces.toPaper,
  ``Qwe.Signed.PaperPieces.certify,
  ``Qwe.Signed.piece_iff_paperPiece,
  ``Qwe.Signed.PaperPiece.piece,
  ``Qwe.Signed.PaperPiece.balanced,
  ``Qwe.Signed.IsRenaming.balanced,
  ``Qwe.Signed.Derivation.finish,
  ``Qwe.Signed.Move.elementaryPiece,
  ``Qwe.Rauzy.PaperChord.proposition25,
  ``Qwe.Rauzy.PaperChord.Junction.solve,
  ``Qwe.Rauzy.PaperChord.Junction.move_left,
  ``Qwe.Rauzy.PaperChord.Junction.move_right,
  ``Qwe.Rauzy.PaperChord.Innermost.uncrossed,
  ``Qwe.Rauzy.Seven.four_terms,
  ``Qwe.Rauzy.Seven.point_trips,
  ``Qwe.Rauzy.Seven.root_deletion,
  ``Qwe.Rauzy.Seven.second_kept,
  ``Qwe.Rauzy.Seven.Forest.subforest,
  ``Qwe.Rauzy.Seven.Hides.fix,
  ``Qwe.Rauzy.Near.definition31,
  ``Qwe.Rauzy.Near.definition31_swap,
  ``Qwe.Rauzy.Near.through_five,
  ``Qwe.Rauzy.Return.first_rotation,
  ``Qwe.Rauzy.Return.Cut.place_gain,
  ``Qwe.Rauzy.Return.Cut.place_hit,
  ``Qwe.Rauzy.Return.Paper.lemma32,
  ``Qwe.Rauzy.Return.Paper.Blocks.opposite,
  ``Qwe.Rauzy.Return.Paper.Blocks.empty,
  ``Qwe.Rauzy.Return.Paper.Blocks.sameGap,
  ``Qwe.Rauzy.Return.Induced.lemma34,
  ``Qwe.Rauzy.Return.Induced.Diagram.leftmost,
  ``Qwe.Rauzy.Return.Induced.Diagram.extra,
  ``Qwe.Rauzy.Return.Induced.Two.trace,
  ``Qwe.Rauzy.Return.Induced.Two.twice,
  ``Qwe.Rauzy.Chains.Model.bipartite,
  ``Qwe.Rauzy.Chains.Model.connected,
  ``Qwe.Rauzy.Diagram.Trace.Backward.prev,
  ``Qwe.Rauzy.Diagram.blocked_states,
  ``Qwe.Rauzy.Markers.closed_walk,
  ``Qwe.Rauzy.Markers.cyclic_route,
  ``Qwe.Rauzy.Markers.Network.short_walk,
  ``Qwe.Rauzy.Markers.PaperLists.oriented,
  ``Qwe.Rauzy.Markers.PaperLists.linear,
  ``Qwe.Rauzy.Markers.PaperLists.gather,
  ``Qwe.Rauzy.Markers.PaperLists.sort,
  ``Qwe.Rauzy.Near.lemma37_reduce,
  ``Qwe.Rauzy.Near.head_chain,
  ``Qwe.Rauzy.Near.stationary,
  ``Qwe.Rauzy.Near.at_start_left,
  ``Qwe.Rauzy.Near.Five.adjust_lists,
  ``Qwe.Rauzy.Near.Five.clear_negative,
  ``Qwe.Rauzy.Near.Five.lift_exchange,
  ``Qwe.Rauzy.Near.Five.fromB,
  ``Qwe.Rauzy.Near.Five.toB,
  ``Qwe.Rauzy.Near.Five.fromC,
  ``Qwe.Rauzy.Near.Five.toC,
  ``Qwe.Rauzy.Near.Five.positive_projection,
  ``Qwe.Rauzy.Near.Five.lift_flip,
  ``Qwe.Rauzy.Near.Five.flip,
  ``Qwe.Rauzy.PaperChord.grouped_cycles,
  ``Qwe.Rauzy.PaperChord.ordered,
  ``Qwe.Rauzy.PaperChord.reduced_pair,
  ``Qwe.Rauzy.Near.cycle_choices,
  ``Qwe.Rauzy.Near.one_free_cycle,
  ``Qwe.Rauzy.Near.cycle_pool,
  ``Qwe.Rauzy.Near.cycle_both,
  ``Qwe.Rauzy.Near.fit_A,
  ``Qwe.Rauzy.Near.Inverse.seven_expansion,
  ``Qwe.Rauzy.Near.Inverse.excluded,
  ``Qwe.Rauzy.Near.Inverse.project,
  ``Qwe.Rauzy.Near.Inverse.insert_rank,
  ``Qwe.Rauzy.Near.Inverse.add_class,
  ``Qwe.Rauzy.Marked.order_after_transport,
  ``Qwe.Rauzy.Marked.four_preparation,
  ``Qwe.Rauzy.Near.clique_reduced,
  ``Qwe.Rauzy.Near.quick_star,
  ``Qwe.Rauzy.PaperChord.Innermost.classify,
  ``Qwe.Rauzy.PaperChord.Innermost.six,
  ``Qwe.Rauzy.PaperChord.Innermost.conditional,
  ``Qwe.Rauzy.PaperChord.Innermost.crossing,
  ``Qwe.Rauzy.PaperChord.Innermost.restore,
  ``Qwe.Rauzy.Return.Induced.solution_snoc,
  ``Qwe.Rauzy.Return.Induced.before_pivot,
  ``Qwe.Rauzy.Return.Induced.back_to_start,
  ``Qwe.Rauzy.Return.Induced.visible_center,
  ``Qwe.Rauzy.Return.Paper.blocks,
  ``Qwe.Rauzy.Return.Paper.ten,
  ``Qwe.Rauzy.proposition11_of_geometry,
  ``Qwe.Rauzy.Move.paper_lt,
  ``Qwe.Rauzy.Path.paper_budget,
  ``Qwe.Rauzy.Near.Five.apply_plan,
  ``Qwe.Rauzy.Near.MarkerFrame.adjust,
  ``Qwe.Rauzy.Near.navigate_along,
  ``Qwe.Rauzy.Near.normal_free]

-- These alternative proofs remain available in the library for comparison.
private def alternatives := [
  ``Qwe.Rauzy.EightPairs.number_eight_arm,
  ``Qwe.Rauzy.EightPairs.number_eight_candidate,
  ``Qwe.Rauzy.Shuffle.Interval.marker_cost,
  ``Qwe.Dual.layout_size,
  ``Qwe.PaperExchange.seven_parity,
  ``Qwe.Entry.noSmallFailures,
  ``Qwe.Rauzy.Promote.Check.nonsingular_ok,
  ``Qwe.Rauzy.Promote.Check.rev_cover,
  ``Qwe.Rauzy.Inversion.Full,
  ``Qwe.Rauzy.Seven.Exchange.coverage,
  ``Qwe.PaperExchange.Link.connected_all,
  ``Qwe.Rauzy.EightPairs.Chain.travel,
  ``Qwe.Rauzy.EightPairs.Coordinates.bridge,
  ``Qwe.Rauzy.Near.only_BC,
  ``Qwe.Rauzy.PaperSix.checked,
  ``Qwe.Rauzy.PaperSix.trip,
  ``Qwe.Rauzy.Promote.first_five,
  ``Qwe.Rauzy.Promote.next_six,
  ``Qwe.Rauzy.Seven.six_only,
  ``Qwe.Rauzy.Seven.remove_tails,
  ``Qwe.Rauzy.PaperChord.project_seven_of_five,
  ``Qwe.Rauzy.PaperChord.seven_of_five,
  ``Qwe.Rauzy.Near.activeAt_ok,
  ``Qwe.Rauzy.Near.active_round,
  ``Qwe.Rauzy.Inversion.one_cycle,
  ``Qwe.Rauzy.Inversion.full_of_one_cycle,
  ``Qwe.Rauzy.Inversion.max_full,
  ``Qwe.Rauzy.Inversion.full_mu,
  ``Qwe.Rauzy.Promote.Emb.mu_le,
  ``Qwe.Rauzy.Marked.Projects.mu_le,
  ``Qwe.Rauzy.Inversion.extend_full,
  ``Qwe.Rauzy.Inversion.mat,
  ``Qwe.Rauzy.Path.round_trip,
  ``Qwe.Rauzy.Round.return_to_source,
  ``Qwe.Rauzy.Marked.lift_visit,
  ``Qwe.Rauzy.Path.return_cost,
  ``Qwe.Rauzy.Plain.dayManea,
  ``Qwe.Rauzy.Near.wide_proposition11,
  ``Qwe.Rauzy.Marked.entry,
  ``Qwe.Rauzy.Seven.coverage,
  ``Qwe.Rauzy.Promote.rev_six,
  ``Qwe.Rauzy.EightPairs.connected_all,
  ``Qwe.Rauzy.Return.rank_claim,
  ``Qwe.Rauzy.Near.anchor_pool,
  ``Qwe.Rauzy.Near.clique_of_embedding,
  ``Qwe.Rauzy.Near.ordered,
  ``Qwe.Rauzy.Promote.case6,
  ``Qwe.Rauzy.Promote.Check.six_checked,
  ``Qwe.Rauzy.Promote.seven_of_five,
  ``Qwe.Rauzy.Promote.project_seven_of_five,
  ``Qwe.Hard.bit_reduction,
  ``Qwe.Runs.charge,
  ``Qwe.Bound.finish,
  ``Qwe.Endpoint.Guided.finish,
  ``Qwe.Endpoint.Guided.shorten,
  ``Qwe.Endpoint.lemma8,
  ``Qwe.accepting_bound,
  ``Qwe.Dual.Pre.charge,
  ``Qwe.Dual.Pre.constants_bound_by_charge,
  ``Qwe.Signed.prefixPotential_filter,
  ``Qwe.Signed.prefixPotential_strict,
  ``Qwe.Signed.Schedule.tight_bound,
  ``Qwe.Rauzy.Move.fuel_lt,
  ``Qwe.balanced_of_one,
  ``Qwe.Rauzy.Win.parity,
  ``Qwe.Rauzy.Seven.prepare_from_six,
  ``Qwe.Rauzy.Seven.no_bypass,
  ``Qwe.Rauzy.Seven.exceptional_parallel,
  ``Qwe.Rauzy.Seven.retain_outside,
  ``Qwe.Rauzy.Return.Critical.split,
  ``Qwe.Rauzy.Return.reduce,
  ``Qwe.Rauzy.Diagram.Trace.Segment.move,
  ``Qwe.Rauzy.Diagram.Trace.Segment.extend,
  ``Qwe.Rauzy.Markers.Hub.linear,
  ``Qwe.Rauzy.PaperChord.general_order,
  ``Qwe.Rauzy.PaperChord.pair,
  ``Qwe.Rauzy.PaperChord.clique_of_embedding,
  ``Qwe.Rauzy.PaperChord.descend,
  ``Qwe.Rauzy.Marked.main,
  ``Qwe.Rauzy.reduction,
  ``Qwe.certificates_of_proposition11,
  ``Qwe.Signed.shorten_of_proposition11,
  ``Qwe.Paper.Appendix.theorem40,
  ``Qwe.Rauzy.Plain.linear_positive]


private def checkProof (env : Environment) (result : Name)
    (needed forbidden : List Name) : Lean.Elab.Command.CommandElabM Unit := do
  let (_, deps) := (traceProof env result).run {}
  logInfo m!"Checking the proof of {result}"
  for c in needed do
    if deps.contains c then logInfo m!"Used: {c}" else logError m!"Not reached: {c}"
  for c in forbidden do
    if deps.contains c then logError m!"Unexpected route: {c}" else logInfo m!"Separate: {c}"

run_cmd do
  let env ← getEnv
  let counts := [``Qwe.FollowPath.steps, ``Qwe.follow_next, ``Qwe.erase_tied_winner, ``Qwe.Paper.lemma7, ``Qwe.Paper.RunCount.totals, ``Qwe.Paper.RunCount.lemma9]
  let diameter := [``Qwe.Endpoint.tied_tags, ``Qwe.main_diameter_reduction, ``Qwe.Paper.lemma8]
  let common := required ++ steps
  checkProof env ``Qwe.Paper.theorem1 (common ++ [``Qwe.common_restrict])
    (alternatives ++ diameter)
  checkProof env ``Qwe.Paper.theorem2 (common ++ counts ++ diameter) alternatives
  checkProof env ``Qwe.Paper.corollary3
    (common ++ counts ++ [``Qwe.Bit.Ordered.compose, ``Qwe.Bit.Ordered.correct, ``Qwe.Bit.Ordered.resources,
      ``Qwe.Bit.verification, ``Qwe.Bit.Model.machine_program, ``Qwe.Bit.Model.membership,
      ``Qwe.Bit.Model.reduction_program, ``Qwe.Bit.Model.hardness,
      ``Qwe.Bit.Model.compile_block, ``Qwe.Bit.Model.activation]) (alternatives ++ diameter)
  checkProof env ``Qwe.Paper.verified
    (common ++ [``Qwe.Paper.corollary3, ``Qwe.Rauzy.Paper.independent])
    ((alternatives.erase ``Qwe.Rauzy.Plain.dayManea) ++ diameter)
  -- Check the argument at each specific use, even when the same lemma also
  -- occurs elsewhere in a main proof.
  checkProof env ``Qwe.Rauzy.Select.connected
    [``Qwe.Rauzy.irred_iff_connected, ``Qwe.Signed.Blocks.inversion_graph, ``Qwe.Signed.Blocks.contiguous]
    []
  checkProof env ``Qwe.Rauzy.EightPairs.enumerate_cut_arm
    [``Qwe.Rauzy.EightPairs.opened_cycles, ``Qwe.Rauzy.EightPairs.Coordinates.restored]
    [``Qwe.Rauzy.EightPairs.number_eight_arm]
  checkProof env ``Qwe.Rauzy.EightPairs.enumerate_cut
    [``Qwe.Rauzy.EightPairs.opened_cycles, ``Qwe.Rauzy.EightPairs.root_neighbors]
    [``Qwe.Rauzy.EightPairs.number_eight_candidate]
  checkProof env ``Qwe.Rauzy.Marked.Cuts.one
    [``Qwe.Rauzy.Marked.Cuts.Code.interval_bound, ``Qwe.Rauzy.Shuffle.Interval.bound, ``Qwe.Rauzy.Shuffle.Plan.length]
    [``Qwe.Rauzy.Shuffle.Interval.marker_cost]
  checkProof env ``Qwe.Rauzy.Near.quick_transfer
    [``Qwe.Rauzy.Near.Transfers.expand_cost]
    []
  checkProof env ``Qwe.Rauzy.Return.Induced.solution_snoc
    [``Qwe.Rauzy.Return.Induced.Run.measured]
    []
  checkProof env ``Qwe.Rauzy.PaperChord.Tour.Quotient.lift_and_read
    [``Qwe.Rauzy.PaperChord.Tour.Quotient.lift_state, ``Qwe.Rauzy.PaperChord.Tour.Restoration.read_back]
    []
  checkProof env ``Qwe.Signed.paper_lemma12
    [``Qwe.Signed.Completion.paper_amortized, ``Qwe.Signed.Extensions.count, ``Qwe.Signed.Chunk.cost, ``Qwe.Signed.SideBlock.elementary]
    []
  checkProof env ``Qwe.Rauzy.PaperChord.Junction.move_left
    [``Qwe.Rauzy.PaperChord.Junction.Indexed.realize, ``Qwe.Rauzy.Near.Type41.via_component, ``Qwe.PaperExchange.type41_all, ``Qwe.Rauzy.Diagram.Numbered.path_iff]
    []
  checkProof env ``Qwe.Rauzy.PaperChord.Junction.move_right
    [``Qwe.Rauzy.PaperChord.Junction.Indexed.realize, ``Qwe.Rauzy.Near.Type41.via_component, ``Qwe.PaperExchange.type41_all, ``Qwe.Rauzy.Diagram.Numbered.path_iff]
    []
  checkProof env ``Qwe.Rauzy.Seven.paper_core
    [``Qwe.Rauzy.Seven.Fixed.coverage, ``Qwe.Rauzy.Seven.Fixed.select, ``Qwe.Rauzy.Seven.Fixed.Walk.paths, ``Qwe.PaperExchange.graph77_forest]
    [``Qwe.Rauzy.Seven.Exchange.coverage, ``Qwe.PaperExchange.seven_parity]
  checkProof env ``Qwe.Rauzy.EightPairs.Coordinates.exchange
    [``Qwe.Rauzy.EightPairs.Panel.Context.join, ``Qwe.Rauzy.EightPairs.Panel.Reading.port, ``Qwe.PaperExchange.eight_prescribe]
    [``Qwe.Rauzy.EightPairs.Coordinates.bridge, ``Qwe.PaperExchange.Link.connected_all, ``Qwe.Rauzy.EightPairs.Chain.travel]
  checkProof env ``Qwe.Rauzy.Seven.opened_high
    [``Qwe.Rauzy.Seven.Deletion.cycle_bound, ``Qwe.Rauzy.Seven.Deletion.count]
    [``Qwe.Rauzy.Inversion.max_full]
  checkProof env ``Qwe.Rauzy.Seven.separating_pair
    [``Qwe.Rauzy.Seven.hidden_bridge, ``Qwe.Rauzy.Seven.hidden_connected, ``Qwe.Rauzy.Seven.Deletion.separate, ``Qwe.Rauzy.Seven.Deletion.bridge]
    [``Qwe.Rauzy.Inversion.mat]
  checkProof env ``Qwe.Rauzy.PaperEntry.six
    [``Qwe.Rauzy.PaperEntry.guarded, ``Qwe.Rauzy.PaperEntry.on_cycle, ``Qwe.Rauzy.PaperEntry.Split.excludes]
    [``Qwe.Rauzy.Inversion.mat]
  checkProof env ``Qwe.Rauzy.Near.cycle_round
    [``Qwe.Rauzy.PaperChord.single_chord, ``Qwe.Rauzy.PaperChord.first_five, ``Qwe.Rauzy.PaperChord.next_six, ``Qwe.Rauzy.PaperChord.trip, ``Qwe.Rauzy.PaperChord.Inner.checked, ``Qwe.Rauzy.PaperChord.Twisted.seven]
    [``Qwe.Rauzy.PaperSix.trip, ``Qwe.Rauzy.Inversion.mat]
  checkProof env ``Qwe.Rauzy.Return.Paper.Groups.delete_empty
    [``Qwe.Rauzy.Seven.Deletion.cycle_bound]
    [``Qwe.Rauzy.Promote.Emb.mu_le]
  checkProof env ``Qwe.Rauzy.Return.Paper.Groups.contract_one
    [``Qwe.Rauzy.Seven.Deletion.cycle_bound]
    [``Qwe.Rauzy.Promote.Emb.mu_le]
  checkProof env ``Qwe.Rauzy.Return.Paper.Groups.parallel_count
    [``Qwe.Rauzy.Return.Paper.Groups.single_cycles, ``Qwe.Rauzy.Seven.bare_cycles]
    [``Qwe.Rauzy.Inversion.mat]
  checkProof env ``Qwe.Rauzy.Near.triple_forbidden
    [``Qwe.Rauzy.Near.TripleCheck.verified, ``Qwe.Rauzy.Near.TripleCheck.incoming, ``Qwe.Rauzy.CycleWalk.test_one, ``Qwe.Rauzy.Near.through_five, ``Qwe.Rauzy.Near.cycle_round]
    [``Qwe.Rauzy.Near.activeAt_ok]
  checkProof env ``Qwe.Rauzy.PaperChord.forbidden
    [``Qwe.Rauzy.PaperChord.crossing_info, ``Qwe.Rauzy.PaperChord.Innermost.crossing,
     ``Qwe.Rauzy.PaperChord.Board.principal, ``Qwe.Rauzy.PaperChord.Innermost.conditional,
     ``Qwe.Rauzy.PaperChord.Innermost.classify]
    [``Qwe.Rauzy.Near.activeAt_ok, ``Qwe.Rauzy.CycleWalk.test_one]
  checkProof env ``Qwe.Rauzy.PaperEntry.clear_tails
    [``Qwe.Rauzy.Promote.clear_round_trip, ``Qwe.Rauzy.Promote.rev_five_labels]
    [``Qwe.Rauzy.Promote.lifted]
  checkProof env ``Qwe.Rauzy.Marked.order_after_transport
    [``Qwe.Rauzy.PaperChord.opposite_sides, ``Qwe.Rauzy.PaperChord.Innermost.choose, ``Qwe.Rauzy.PaperChord.forbidden, ``Qwe.Rauzy.Near.triple_forbidden]
    [``Qwe.Rauzy.Near.only_BC]
  -- General statements and finite tables are tested at their own roots.
  checkProof env ``Qwe.Rauzy.Diagram.Numbered.eight_readings
    [``Qwe.PaperExchange.finiteCheck23,
      ``Qwe.PaperExchange.eight_checks,
      ``Qwe.Rauzy.Diagram.Numbered.shared,
      ``Qwe.Rauzy.Diagram.Numbered.identify,
      ``Qwe.Rauzy.Diagram.Reconstruct.unique] []
  checkProof env ``Qwe.Rauzy.PaperChord.Tour.projection_rank
    [``Qwe.Rauzy.PaperChord.Tour.projection_quotient,
      ``Qwe.Rauzy.PaperChord.Tour.quotient_rank,
      ``Qwe.Rauzy.PaperChord.Tour.principal_on_frame] []
  checkProof env ``Qwe.Rauzy.PaperChord.Tour.noninitial
    [``Qwe.Rauzy.PaperChord.Tour.projection_quotient,
      ``Qwe.Rauzy.PaperChord.Tour.Quotient.contracts] []
  checkProof env ``Qwe.Rauzy.PaperChord.Tour.rank_of_deletion
    [``Qwe.Rauzy.PaperChord.Tour.exists_quotient,
      ``Qwe.Rauzy.PaperChord.Tour.Quotient.edge_iff,
      ``Qwe.Rauzy.PaperChord.Tour.quotient_rank,
      ``Qwe.Rauzy.PaperChord.Tour.Quotient.contracts,
      ``Qwe.Rauzy.PaperChord.Tour.Contracts.expand,
      ``Qwe.Rauzy.PaperChord.Tour.circuit_nullity,
      ``Qwe.Rauzy.PaperChord.Tour.principal_on_frame] []
  checkProof env ``Qwe.Rauzy.Diagram.Numbered.path_iff
    [``Qwe.Rauzy.Diagram.Numbered.encode,
      ``Qwe.Rauzy.Diagram.Numbered.decode,
      ``Qwe.Rauzy.Diagram.Numbered.backward,
      ``Qwe.Rauzy.Diagram.Numbered.forward,
      ``Qwe.PaperExchange.Fields.switch_spec,
      ``Qwe.Rauzy.Diagram.blocked] []
  checkProof env ``Qwe.Rauzy.Diagram.Numbered.exchange_five
    [``Qwe.Rauzy.Diagram.Numbered.join,
      ``Qwe.Rauzy.Diagram.Numbered.reach,
      ``Qwe.Rauzy.Diagram.Reconstruct.unique,
      ``Qwe.PaperExchange.Five.component] []
  checkProof env ``Qwe.Rauzy.Diagram.Numbered.exchange_edge
    [``Qwe.PaperExchange.corresponding_paths,
      ``Qwe.Rauzy.Diagram.Numbered.lifted,
      ``Qwe.Rauzy.Diagram.Numbered.join,
      ``Qwe.Rauzy.Path.lift,
      ``Qwe.Rauzy.Equivalent.expand] []
  checkProof env ``Qwe.Rauzy.Diagram.Numbered.clear_five
    [``Qwe.PaperExchange.finiteCheck23,
      ``Qwe.Rauzy.Diagram.Numbered.lifted] []
  checkProof env ``Qwe.Rauzy.Diagram.Reconstruct.cycles_iff
    [``Qwe.Rauzy.Diagram.Reconstruct.recover] []
  checkProof env ``Qwe.Rauzy.irred_iff_connected
    [``Qwe.Signed.Blocks.inversion_graph] []
  checkProof env ``Qwe.Rauzy.Near.lemma36_all
    [``Qwe.Rauzy.Near.lemma36, ``Qwe.Rauzy.Near.standard_plan,
      ``Qwe.Rauzy.Markers.PaperLists.linear] []
  checkProof env ``Qwe.Rauzy.Near.lemma37_first
    [``Qwe.Rauzy.Near.lemma37_reduce, ``Qwe.Rauzy.Near.only_BC] []
  checkProof env ``Qwe.Entry.Distance.entry_table
    [``Qwe.Entry.Distance.reverse_bfs, ``Qwe.Entry.Distance.maxima] []
  checkProof env ``Qwe.Rauzy.Plain.PositiveSix.finiteCheck42_1
    [``Qwe.Rauzy.Plain.PositiveSix.inA_iff, ``Qwe.Rauzy.Plain.PositiveSix.seven,
      ``Qwe.Rauzy.Plain.PositiveSix.reverse_excluded] []
  let sharp := [``Qwe.Rauzy.Appendix.cubic_of_claims, ``Qwe.Rauzy.Appendix.linear_cost,
    ``Qwe.Signed.sharp_balanced, ``Qwe.Paper.Appendix.theorem40_from_system]
  checkProof env ``Qwe.Paper.Appendix.theorem40_of_lemma41
    (sharp ++ [``Qwe.Rauzy.Appendix.walk_of_lemma41]) [``Qwe.Rauzy.Plain.linear_positive]
  checkProof env ``Qwe.Paper.Appendix.theorem40_of_two
    (sharp ++ [``Qwe.Rauzy.Plain.linear_positive, ``Qwe.Rauzy.Plain.Linear.standard_path]) []
  checkProof env ``Qwe.Paper.verified [``Qwe.Paper.corollary3, ``Qwe.Rauzy.Paper.independent] []

#print Qwe.Rauzy.Paper.Diameter811
#print Qwe.Paper.Corollary3
#check Qwe.Rauzy.Paper.round_lift
#check Qwe.Rauzy.Paper.lemma22
#check Qwe.Rauzy.Paper.lemma17_2
#print Qwe.Rauzy.PaperChord.Tour.Closed
#print Qwe.Rauzy.PaperChord.Tour.Presents
#print Qwe.Rauzy.PaperChord.Tour.Formula
#check Qwe.Rauzy.PaperChord.Tour.circuit_nullity
#print axioms Qwe.Rauzy.PaperChord.Tour.circuit_nullity
#check Qwe.Rauzy.PaperChord.Board.circuit_nullity
#check Qwe.Rauzy.PaperChord.first_split
#check Qwe.Rauzy.PaperChord.seven_of_five
#check Qwe.PaperExchange.finiteCheck23
#check Qwe.PaperExchange.seven_counts
#check Qwe.PaperExchange.eight_counts
#check Qwe.PaperExchange.entry14
#check Qwe.Rauzy.Seven.four_terms
#check Qwe.Rauzy.Seven.point_trips
#check Qwe.Rauzy.PaperChord.proposition25
#check Qwe.Entry.cuts_iff
#check Qwe.Entry.Distance.entry_table
#check Qwe.Rauzy.Return.Paper.ten
#check Qwe.Rauzy.Marked.paper_entry_path
#check Qwe.Rauzy.Seven.paper_reduce_cost
#check Qwe.PaperExchange.Link.connected_all
#check Qwe.Rauzy.Near.lemma36_all
#check Qwe.Rauzy.Near.lemma37_first
#check Qwe.Rauzy.Near.clique_reduced
#check Qwe.Rauzy.Near.root_half_two
#check Qwe.Rauzy.Return.Paper.blocks
#check Qwe.Rauzy.Return.Paper.Blocks.before
#check Qwe.Rauzy.Return.Paper.Blocks.initial
#check Qwe.Rauzy.Marked.paper_lemma20
#check Qwe.Rauzy.Return.Paper.separated
#check Qwe.Rauzy.Marked.paper_lemma21_path
#check Qwe.Paper.proposition11
#check Qwe.Paper.theorem1
#check Qwe.Paper.theorem2
#check Qwe.Paper.corollary3
#check Qwe.Bit.Ordered.valid_transfer
#check Qwe.Bit.Ordered.transfer
#check Qwe.Bit.Ordered.compose
#check Qwe.Rauzy.Paper.independent
#check Qwe.Paper.verified
#print axioms Qwe.PaperExchange.finiteCheck23
#print axioms Qwe.Paper.theorem1
#print axioms Qwe.Paper.theorem2
#print axioms Qwe.Paper.corollary3
#print axioms Qwe.Paper.verified

#print Qwe.Paper.Appendix.Theorem40
#print Qwe.Rauzy.Plain.TwoRepresentatives
#check Qwe.Paper.Appendix.theorem40_of_lemma41
#check Qwe.Paper.Appendix.lemma41_of_two
#check Qwe.Paper.Appendix.theorem40_of_two
#check Qwe.Rauzy.Plain.PositiveSix.class_size
#check Qwe.Rauzy.Plain.PositiveSix.finiteCheck42_1
#print axioms Qwe.Rauzy.Plain.PositiveSix.finiteCheck42_1
#print axioms Qwe.Paper.Appendix.theorem40_of_two

-- Reconstruction, contraction, numbered paths, and manuscript steps.
#check Qwe.Rauzy.Diagram.Reconstruct.recover
#check Qwe.Rauzy.Diagram.Reconstruct.unique
#check Qwe.Rauzy.Diagram.Reconstruct.cycles_iff
#check Qwe.Rauzy.Diagram.Reconstruct.bare_iff
#check Qwe.Rauzy.Diagram.Reconstruct.Example.three
#check Qwe.Signed.Blocks.inversion_graph
#check Qwe.Rauzy.irred_iff_connected
#check Qwe.Rauzy.Return.Paper.inside_step
#print axioms Qwe.Rauzy.Return.Paper.inside_step
#check Qwe.Signed.paper_lemma12
#check Qwe.Signed.paper_balanced
#print axioms Qwe.Signed.paper_lemma12
#print Qwe.Signed.RunPrefix
#print Qwe.Signed.PaperPiece
#print Qwe.Signed.PaperPieces
#check Qwe.Signed.piece_iff_paperPiece
#check Qwe.Signed.pieces_iff_paperPieces
#print axioms Qwe.Signed.pieces_iff_paperPieces
#print Qwe.Signed.AllowedPrefix
#print Qwe.Signed.Piece
#print Qwe.FollowPath
#print Qwe.Rauzy.Return.Induced.Run
#check Qwe.Rauzy.Return.Induced.Run.measured
#check Qwe.Rauzy.Near.Transfers.expand_cost
#check Qwe.Rauzy.EightPairs.Coordinates.restored_irred
#check Qwe.Rauzy.PaperChord.Tour.Quotient.lift_and_read
#print axioms Qwe.Rauzy.PaperChord.Tour.Quotient.lift_and_read
#check Qwe.Rauzy.PaperChord.Tour.exists_quotient
#check Qwe.Rauzy.PaperChord.Tour.deletion_order
#check Qwe.Rauzy.PaperChord.Tour.cut_of_fuse
#check Qwe.Rauzy.PaperChord.Tour.quotient_rank
#check Qwe.Rauzy.PaperChord.Tour.Contracts.rank
#check Qwe.Rauzy.PaperChord.Tour.rank_of_deletion
#check Qwe.Rauzy.PaperChord.Tour.noninitial
#check Qwe.Rauzy.PaperChord.Tour.projection_rank
#check Qwe.Rauzy.Diagram.Numbered.one_move
#check Qwe.Rauzy.Diagram.Numbered.path_iff
#check Qwe.Rauzy.Diagram.Numbered.number
#check Qwe.Rauzy.Diagram.Numbered.from_cycles
#check Qwe.Rauzy.Diagram.Numbered.join
#check Qwe.Rauzy.Diagram.Numbered.exchange_five
#check Qwe.Rauzy.Diagram.Numbered.clear_five
#check Qwe.Rauzy.Diagram.Numbered.exchange_edge
#check Qwe.Rauzy.Diagram.Numbered.shared
#check Qwe.Rauzy.Diagram.Numbered.eight_readings
#check Qwe.Rauzy.Seven.Endpoint.endpoint_lemma
#check Qwe.Rauzy.Return.Induced.gap_rule
#check Qwe.Rauzy.Paper.literal_return
#check Qwe.Rauzy.Near.Type41.exchange
#print axioms Qwe.Rauzy.Diagram.Reconstruct.recover
#print axioms Qwe.Rauzy.Diagram.Reconstruct.unique
#print axioms Qwe.Rauzy.Diagram.Reconstruct.cycles_iff
#print axioms Qwe.Rauzy.Diagram.Reconstruct.bare_iff
#print axioms Qwe.Rauzy.Diagram.Reconstruct.Example.three
#print axioms Qwe.Signed.Blocks.inversion_graph
#print axioms Qwe.Rauzy.irred_iff_connected
#print axioms Qwe.Rauzy.PaperChord.Tour.exists_quotient
#print axioms Qwe.Rauzy.PaperChord.Tour.deletion_order
#print axioms Qwe.Rauzy.PaperChord.Tour.cut_of_fuse
#print axioms Qwe.Rauzy.PaperChord.Tour.quotient_rank
#print axioms Qwe.Rauzy.PaperChord.Tour.Contracts.rank
#print axioms Qwe.Rauzy.PaperChord.Tour.rank_of_deletion
#print axioms Qwe.Rauzy.PaperChord.Tour.noninitial
#print axioms Qwe.Rauzy.PaperChord.Tour.projection_rank
#print axioms Qwe.Rauzy.Diagram.Numbered.one_move
#print axioms Qwe.Rauzy.Diagram.Numbered.path_iff
#print axioms Qwe.Rauzy.Diagram.Numbered.number
#print axioms Qwe.Rauzy.Diagram.Numbered.from_cycles
#print axioms Qwe.Rauzy.Diagram.Numbered.join
#print axioms Qwe.Rauzy.Diagram.Numbered.exchange_five
#print axioms Qwe.Rauzy.Diagram.Numbered.clear_five
#print axioms Qwe.Rauzy.Diagram.Numbered.exchange_edge
#print axioms Qwe.Rauzy.Diagram.Numbered.shared
#print axioms Qwe.Rauzy.Diagram.Numbered.eight_readings
#print axioms Qwe.Rauzy.Seven.Endpoint.endpoint_lemma
#print axioms Qwe.Rauzy.Return.Induced.gap_rule
#print axioms Qwe.Rauzy.Paper.literal_return
#print axioms Qwe.Rauzy.Near.Type41.exchange
