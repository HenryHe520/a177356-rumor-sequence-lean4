import H1Bands
import H1BinaryCost
import H1Bits
import H1Block
import H1Branch
import H1Coalesce27
import H1CoalesceCounterexample
import H1Complexity
import H1Core
import H1Cutoff
import H1Distinct
import H1Dyadic
import H1Entropy
import H1Excursion
import H1ExitGraph
import H1ExitRecurrence
import H1ExitSieve
import H1ExitTransition
import H1FirstHit
import H1Fold
import H1Four
import H1Grid
import H1Half
import H1InverseExit
import H1LayerPack
import H1MatchBounds
import H1Missing
import H1Observe
import H1Potential
import H1Prices
import H1Quarter
import H1ResiduePack
import H1Return
import H1ReturnGap
import H1ReturnTriple
import H1Rounding
import H1SecondDiff
import H1Sharp
import H1Six
import H1Slope
import H1SmallHit
import H1SmallResidue
import H1Spacing
import H1Squarefree
import H1Strict
import H1Support
import H1Synthesis
import H1TripleLag
import H1UnitChain
import H1Universal
import H1WeightLoss
import H1Window
#print axioms RumorH1.Coalesce27.runScale_add
#print axioms RumorH1.Coalesce27.orbit1_six
#print axioms RumorH1.Coalesce27.orbit1_6n
#print axioms RumorH1.Coalesce27.orbit2_six
#print axioms RumorH1.Coalesce27.orbit2_6n
#print axioms RumorH1.Coalesce27.runScale_zero_future
#print axioms RumorH1.Coalesce27.gap_6n
#print axioms RumorH1.Coalesce27.non_coalescing_coset_27
#print axioms RumorH1.Coalesce27.positive_and_non_coalescing_27
#print axioms RumorH1.Coalesce27.seeds_coset
#print axioms RumorH1.Coalesce49.runScale_add
#print axioms RumorH1.Coalesce49.orbit1_six
#print axioms RumorH1.Coalesce49.orbit1_6n
#print axioms RumorH1.Coalesce49.orbit2_six
#print axioms RumorH1.Coalesce49.orbit2_6n
#print axioms RumorH1.Coalesce49.runScale_zero_future
#print axioms RumorH1.Coalesce49.non_coalescing_coset_49
#print axioms RumorH1.tail_eq
#print axioms RumorH1.restart
#print axioms RumorH1.zero_stays
#print axioms RumorH1.run_zero
#print axioms RumorH1.zero_at_of_dies_of_le
#print axioms RumorH1.dies_of_merge
#print axioms RumorH1.dies_of_merge_zero
#print axioms RumorH1.dies_of_predecessor
#print axioms RumorH1.dies_odd_even_seed
#print axioms RumorH1.dies_odd_odd_seed
#print axioms RumorH1.run_one
#print axioms RumorH1.run_two
#print axioms RumorH1.add_mod_eq_of_lt
#print axioms RumorH1.two_mul_mod_succ
#print axioms RumorH1.two_mul_pred_mod
#print axioms RumorH1.dies_odd_layer
#print axioms RumorH1.boundaryPartner_step1
#print axioms RumorH1.boundaryPartner_lt
#print axioms RumorH1.boundary_self_two
#print axioms RumorH1.boundaryPartner_two
#print axioms RumorH1.boundary_merge_two
#print axioms RumorH1.dies_even_of_prev
#print axioms RumorH1.h1_of_base_and_merge
#print axioms RumorH1.Aset_eq_Eset_iff_MLe
#print axioms RumorH1.run_eq_prev_of_mod
#print axioms RumorH1.deadBy_odd
#print axioms RumorH1.deadBy_even
#print axioms RumorH1.deadBy_even_image_sets
#print axioms RumorH1.Missing.mass_zero
#print axioms RumorH1.Missing.period
#print axioms RumorH1.Missing.period_mul
#print axioms RumorH1.Missing.split_mass
#print axioms RumorH1.Missing.double_mass
#print axioms RumorH1.Missing.cancel_double
#print axioms RumorH1.Missing.cancel_sums
#print axioms RumorH1.Missing.flat_down
#print axioms RumorH1.Missing.flat_balanced
#print axioms RumorH1.Missing.flat_dvd
#print axioms RumorH1.WeightLoss.val_unique
#print axioms RumorH1.WeightLoss.weight_val
#print axioms RumorH1.WeightLoss.tag_val
#print axioms RumorH1.WeightLoss.skip_le_missing
#print axioms RumorH1.WeightLoss.loss
#print axioms RumorH1.WeightLoss.flat_requires
#print axioms RumorH1.WeightLoss.nonflat
#print axioms RumorH1.Branch.halve_len
#print axioms RumorH1.Branch.kids
#print axioms RumorH1.Branch.weights_succ
#print axioms RumorH1.Branch.freq_succ
#print axioms RumorH1.Branch.tree_le
#print axioms RumorH1.Branch.tree_const_bound
#print axioms RumorH1.Branch.cap_bound
#print axioms RumorH1.Branch.cap_eq_flat
#print axioms RumorH1.Branch.cap_drop
#print axioms RumorH1.Potential.bank_balance
#print axioms RumorH1.Potential.bank_bound
#print axioms RumorH1.Potential.spend
#print axioms RumorH1.Potential.pot_bound
#print axioms RumorH1.Potential.pot_spend
#print axioms RumorH1.Potential.support_bound
#print axioms RumorH1.Potential.support_cost
#print axioms RumorH1.Potential.finite_bound
#print axioms RumorH1.Quarter.ord_nd
#print axioms RumorH1.Quarter.valid_K
#print axioms RumorH1.Quarter.block_bound
#print axioms RumorH1.Quarter.cost_energy
#print axioms RumorH1.Quarter.energy_even
#print axioms RumorH1.Quarter.energy_cube
#print axioms RumorH1.Quarter.cost_cube
#print axioms RumorH1.Quarter.support_quarter
#print axioms RumorH1.Window.forward
#print axioms RumorH1.Window.step_cases
#print axioms RumorH1.Window.lower
#print axioms RumorH1.Window.mirror
#print axioms RumorH1.Window.upper
#print axioms RumorH1.Window.high_low
#print axioms RumorH1.Window.two
#print axioms RumorH1.Window.no_low
#print axioms RumorH1.Window.h1_iff_narrow
#print axioms RumorH1.Return.three_step_window
#print axioms RumorH1.Return.windowState_of_R_data
#print axioms RumorH1.Return.narrow_iff_R
#print axioms RumorH1.Return.endpoint_r_zero
#print axioms RumorH1.Return.h1_iff_window_R
#print axioms RumorH1.Block.gap_min
#print axioms RumorH1.Block.gap_max
#print axioms RumorH1.Block.gap_eight
#print axioms RumorH1.Block.first_two_out
#print axioms RumorH1.Block.rank_drop
#print axioms RumorH1.Block.h1_iff_exit
#print axioms RumorH1.Four.run_four_eq
#print axioms RumorH1.Four.rem3_lt_succ
#print axioms RumorH1.Four.branchA_spec
#print axioms RumorH1.Four.branchB_spec
#print axioms RumorH1.Four.firstReturn4_iff_branches
#print axioms RumorH1.Four.wfollow_affine
#print axioms RumorH1.Four.wfollow_affine_int
#print axioms RumorH1.Four.hval_pos
#print axioms RumorH1.Four.ew_scale
#print axioms RumorH1.Four.ew_zero_dvd
#print axioms RumorH1.Four.branch_word_coefficients
#print axioms RumorH1.Bits.step
#print axioms RumorH1.Bits.bridge
#print axioms RumorH1.Bits.run_affine
#print axioms RumorH1.Dyadic.bits_length
#print axioms RumorH1.Dyadic.bits_len
#print axioms RumorH1.Dyadic.bits_mem
#print axioms RumorH1.Dyadic.bits_wvalid
#print axioms RumorH1.Dyadic.bits_wfollow
#print axioms RumorH1.Dyadic.bits_take
#print axioms RumorH1.Dyadic.bits_append
#print axioms RumorH1.Dyadic.bits_suffix
#print axioms RumorH1.Dyadic.bits_prefix_eq
#print axioms RumorH1.Dyadic.Cw_lt_pow
#print axioms RumorH1.Dyadic.Cw_eq_zero
#print axioms RumorH1.Dyadic.Cw_eq_max
#print axioms RumorH1.Dyadic.eq_replicate_zero_of_Cw_zero
#print axioms RumorH1.Dyadic.run_le_layer
#print axioms RumorH1.Dyadic.run_add
#print axioms RumorH1.Dyadic.run_one_of_bit_zero
#print axioms RumorH1.Dyadic.run_one_of_bit_one
#print axioms RumorH1.Dyadic.run_of_bits_zero
#print axioms RumorH1.Dyadic.mirror_of_bits_one
#print axioms RumorH1.Dyadic.run_diff_affine
#print axioms RumorH1.Dyadic.mid_pair_int
#print axioms RumorH1.Dyadic.int_mul_eq_zero_bounds
#print axioms RumorH1.Dyadic.int_mul_eq_one_bounds
#print axioms RumorH1.Dyadic.dyadic_target
#print axioms RumorH1.Sharp.zeros
#print axioms RumorH1.Sharp.block
#print axioms RumorH1.Sharp.exact_match
#print axioms RumorH1.Sharp.stronger_bound_fails
#print axioms RumorH1.Sharp.approach_two
#print axioms RumorH1.MatchBounds.le_two_pow
#print axioms RumorH1.MatchBounds.same_orbit_no_two_h
#print axioms RumorH1.MatchBounds.same_orbit_length_upper
#print axioms RumorH1.MatchBounds.sharp_match_bounds
#print axioms RumorH1.SmallResidue.run_lt_layer
#print axioms RumorH1.SmallResidue.bits_zero_of_zero
#print axioms RumorH1.SmallResidue.dyadic_tail_J_01
#print axioms RumorH1.SmallResidue.dyadic_small_residue_dichotomy
#print axioms RumorH1.SmallResidue.dyadic_small_residue_min
#print axioms RumorH1.SmallResidue.dyadic_two_scale_upper
#print axioms RumorH1.SmallResidue.same_orbit_dyadic_overlap
#print axioms RumorH1.SmallResidue.same_orbit_dyadic_unified
#print axioms RumorH1.SecondDiff.second_diff_step
#print axioms RumorH1.SecondDiff.second_diff_pow
#print axioms RumorH1.SecondDiff.delta0_eq_ew
#print axioms RumorH1.SecondDiff.second_diff_abs_upper
#print axioms RumorH1.SecondDiff.Cw_append
#print axioms RumorH1.SecondDiff.Dw_append
#print axioms RumorH1.SecondDiff.repeatWord_length
#print axioms RumorH1.SecondDiff.hval_add_mul
#print axioms RumorH1.SecondDiff.Cw_repeat_nat
#print axioms RumorH1.SecondDiff.Cw_repeat
#print axioms RumorH1.SecondDiff.Dw_repeat
#print axioms RumorH1.SecondDiff.ew_repeat
#print axioms RumorH1.SecondDiff.Cw_inj
#print axioms RumorH1.SecondDiff.natToBits_length
#print axioms RumorH1.SecondDiff.natToBits_mem
#print axioms RumorH1.SecondDiff.Cw_natToBits
#print axioms RumorH1.SecondDiff.Dw_all_zero
#print axioms RumorH1.SecondDiff.Dw_all_one
#print axioms RumorH1.SecondDiff.pigeonhole_nat
#print axioms RumorH1.SecondDiff.exists_pow2_dvd_lt
#print axioms RumorH1.SecondDiff.ew_ne_zero_of_word
#print axioms RumorH1.SecondDiff.ew_ne_zero_of_bits
#print axioms RumorH1.SecondDiff.second_diff_power_bound
#print axioms RumorH1.SecondDiff.universal_lag_bound
#print axioms RumorH1.Complexity.affine
#print axioms RumorH1.Complexity.diff
#print axioms RumorH1.Complexity.small_multiple
#print axioms RumorH1.Complexity.collinear
#print axioms RumorH1.Complexity.predicted_step
#print axioms RumorH1.Complexity.transport
#print axioms RumorH1.Complexity.predicted_ne
#print axioms RumorH1.Complexity.separating_word
#print axioms RumorH1.Complexity.list_collision
#print axioms RumorH1.Complexity.count_by_type
#print axioms RumorH1.Complexity.complexity_bound
#print axioms RumorH1.Complexity.dictionary_bound
#print axioms RumorH1.ExitRecurrence.mismatch_exists
#print axioms RumorH1.ExitRecurrence.zero_or_exit
#print axioms RumorH1.ExitRecurrence.zero_or_exit_from
#print axioms RumorH1.ExitRecurrence.dies_iff_eventually_no_exit
#print axioms RumorH1.ExitTransition.adjacent_exit_shape
#print axioms RumorH1.ExitTransition.y_step
#print axioms RumorH1.ExitTransition.flip_iff
#print axioms RumorH1.ExitTransition.exists_next_exit
#print axioms RumorH1.ExitTransition.exists_next_exit_bound
#print axioms RumorH1.ExitTransition.shape_closed_forms
#print axioms RumorH1.InverseExit.realizes_eq
#print axioms RumorH1.InverseExit.one_check_iff
#print axioms RumorH1.InverseExit.covered_of_shape
#print axioms RumorH1.InverseExit.one_check_iff_of_shape
#print axioms RumorH1.InverseExit.qshape_of_shape
#print axioms RumorH1.ExitGraph.missing_hend_counterexample
#print axioms RumorH1.ExitGraph.old_statement_without_hend_false
#print axioms RumorH1.ExitGraph.realizes_qshape_adjacent_exit
#print axioms RumorH1.ExitGraph.edge_iff_cert
#print axioms RumorH1.ExitGraph.edge_gap_bound
#print axioms RumorH1.ExitSieve.meet_persists
#print axioms RumorH1.ExitSieve.dies_iff_of_meet
#print axioms RumorH1.ExitSieve.kept_is_source
#print axioms RumorH1.ExitSieve.h1_iff_kept
#print axioms RumorH1.ExitSieve.h1_iff_source
#print axioms RumorH1.ExitSieve.kept_block_range
#print axioms RumorH1.ExitSieve.kept_block_injective
#print axioms RumorH1.ResiduePack.code_lt
#print axioms RumorH1.ResiduePack.code_mod
#print axioms RumorH1.ResiduePack.slots_growth
#print axioms RumorH1.ResiduePack.slots_height
#print axioms RumorH1.ResiduePack.label_lt
#print axioms RumorH1.ResiduePack.label_inj
#print axioms RumorH1.ResiduePack.capacity_height
#print axioms RumorH1.ResiduePack.block_pack
#print axioms RumorH1.FirstHit.dw_bound
#print axioms RumorH1.FirstHit.realize_zero_word
#print axioms RumorH1.FirstHit.first_zero_iff_hit
#print axioms RumorH1.FirstHit.kept_dies_iff_meets
#print axioms RumorH1.FirstHit.h1_iff_meets
#print axioms RumorH1.FirstHit.hit_shift
#print axioms RumorH1.SmallHit.realize_before_small
#print axioms RumorH1.SmallHit.raw_forces_small
#print axioms RumorH1.SmallHit.first_small_iff_min_raw
#print axioms RumorH1.SmallHit.unit_layer_mod16
#print axioms RumorH1.SmallHit.h1_iff_word_and_unit
#print axioms RumorH1.SmallHit.unit_next_small_exists
#print axioms RumorH1.SmallHit.first_small_unique
#print axioms RumorH1.Squarefree.isPrime_two_le
#print axioms RumorH1.Squarefree.isPrime_one_lt
#print axioms RumorH1.Squarefree.isPrime_pos
#print axioms RumorH1.Squarefree.isPrime_coprime_of_not_dvd
#print axioms RumorH1.Squarefree.isPrime_dvd_mul
#print axioms RumorH1.Squarefree.isPrime_dvd_pow
#print axioms RumorH1.Squarefree.isPrime_not_dvd_one
#print axioms RumorH1.Squarefree.exists_prime_dvd
#print axioms RumorH1.Squarefree.odd_of_dvd_odd
#print axioms RumorH1.Squarefree.isPrime_ge_three_of_odd
#print axioms RumorH1.Squarefree.exists_order_of_odd
#print axioms RumorH1.Squarefree.order_dvd_of_dvd
#print axioms RumorH1.Squarefree.prime_dvd_geom
#print axioms RumorH1.Squarefree.prime_power_lift
#print axioms RumorH1.Squarefree.exists_largest_prime_power
#print axioms RumorH1.Squarefree.not_pow_dvd_of_order
#print axioms RumorH1.Squarefree.periodic_denom_dvd
#print axioms RumorH1.Squarefree.firstBits_length
#print axioms RumorH1.Squarefree.firstBits_binary
#print axioms RumorH1.Squarefree.scaled_affine
#print axioms RumorH1.Squarefree.ewScaled_ne_zero_of_word
#print axioms RumorH1.Squarefree.ew_ne_zero_squarefree
#print axioms RumorH1.Squarefree.squarefree_three
#print axioms RumorH1.Squarefree.ew_ne_zero_one_third
#print axioms RumorH1.Synthesis.keptWord_of_hasSmallWord
#print axioms RumorH1.Synthesis.h1_iff_keptWord_and_unit
#print axioms RumorH1.TripleLag.mapped
#print axioms RumorH1.TripleLag.middle
#print axioms RumorH1.TripleLag.tail_range
#print axioms RumorH1.TripleLag.after_prefix
#print axioms RumorH1.TripleLag.no_long_match
#print axioms RumorH1.TripleLag.same_orbit_b3
#print axioms RumorH1.UnitChain.link_spec
#print axioms RumorH1.UnitChain.chain_run
#print axioms RumorH1.UnitChain.chain_never_dies
#print axioms RumorH1.UnitChain.chain_of_survivor
#print axioms RumorH1.UnitChain.unit_iff_word_noChain
#print axioms RumorH1.UnitChain.h1_iff_kept_unit_noChain
#print axioms RumorH1.UnitChain.h1_iff_word_noChain
#print axioms RumorH1.Fold.rep_zero
#print axioms RumorH1.Fold.rep_step
#print axioms RumorH1.Fold.top_bounds
#print axioms RumorH1.Fold.seen_succ
#print axioms RumorH1.Fold.top_rep
#print axioms RumorH1.Fold.positive_iff
#print axioms RumorH1.Fold.unit_exact
#print axioms RumorH1.Fold.top_or_zero
#print axioms RumorH1.Fold.raw_one_at_time
#print axioms RumorH1.Fold.primitive_step
#print axioms RumorH1.Fold.primitive_exact
#print axioms RumorH1.Fold.primitive_at_time
#print axioms RumorH1.Fold.dies_iff_boundary
#print axioms RumorH1.Fold.false_primitive_iff
#print axioms RumorH1.Fold.top_add
#print axioms RumorH1.Fold.all_iff_recurrent_boundary
#print axioms RumorH1.Fold.top_fold
#print axioms RumorH1.Fold.rep_fold
#print axioms RumorH1.Fold.unit_iff_tent
#print axioms RumorH1.ReturnGap.weight_sandwich
#print axioms RumorH1.ReturnGap.grid
#print axioms RumorH1.ReturnGap.gap_size
#print axioms RumorH1.ReturnGap.separated
#print axioms RumorH1.ReturnGap.consecutive
#print axioms RumorH1.ReturnGap.chain_bound
#print axioms RumorH1.ReturnTriple.suffix_grid
#print axioms RumorH1.ReturnTriple.determinant
#print axioms RumorH1.ReturnTriple.triple
#print axioms RumorH1.ReturnTriple.pref_bounds
#print axioms RumorH1.ReturnTriple.two_codes
#print axioms RumorH1.ReturnTriple.no_three
#print axioms RumorH1.ReturnTriple.no_five
#print axioms RumorH1.ReturnTriple.no_six
#print axioms RumorH1.Six.six_in_window
#print axioms RumorH1.Six.explicit_window
#print axioms RumorH1.Six.six_log
#print axioms RumorH1.Six.six_returns
#print axioms RumorH1.Six.chain_six
#print axioms RumorH1.Slope.slope_between
#print axioms RumorH1.Slope.predicted_add
#print axioms RumorH1.Slope.interior
#print axioms RumorH1.Slope.predict_inj
#print axioms RumorH1.Slope.distinct_short
#print axioms RumorH1.Slope.two_scales
#print axioms RumorH1.Slope.scaled_count
#print axioms RumorH1.Entropy.amplify
#print axioms RumorH1.Entropy.dies_of_cover
#print axioms RumorH1.Entropy.power_test
#print axioms RumorH1.Entropy.dies_iff_sparse
#print axioms RumorH1.Entropy.H1_iff_sparse
#print axioms RumorH1.Spacing.recover
#print axioms RumorH1.Spacing.fits_mono
#print axioms RumorH1.Spacing.fits_split
#print axioms RumorH1.Spacing.fits_tag
#print axioms RumorH1.Spacing.no_near
#print axioms RumorH1.Spacing.band
#print axioms RumorH1.Spacing.exceptional
#print axioms RumorH1.Half.dies_half
#print axioms RumorH1.Half.dies_of_square
#print axioms RumorH1.Half.square_bound
#print axioms RumorH1.Half.dies_iff_square
#print axioms RumorH1.Strict.strict_square
#print axioms RumorH1.Support.tree_card
#print axioms RumorH1.Support.allowed_bound
#print axioms RumorH1.Support.mass_pos
#print axioms RumorH1.Support.orbit_sum
#print axioms RumorH1.Support.orbit_mem
#print axioms RumorH1.Support.late_mem
#print axioms RumorH1.LayerPack.allowed_shift
#print axioms RumorH1.LayerPack.key_size
#print axioms RumorH1.LayerPack.key_injective_mod
#print axioms RumorH1.LayerPack.ticket_of_hit
#print axioms RumorH1.LayerPack.long_ticket
#print axioms RumorH1.LayerPack.h1_iff_kept_long
#print axioms RumorH1.Observe.unbounded_true
#print axioms RumorH1.Observe.allDie_iff_obsWordOn_and_longUnitDies
#print axioms RumorH1.Observe.allDie_iff_obsWord_and_longUnitDies
#print axioms RumorH1.Observe.theorem_8_2
#print axioms RumorH1.Observe.allDie_iff_obsWord_unbounded
#print axioms RumorH1.Observe.mem_D
#print axioms RumorH1.Observe.allDie_iff_cohorts_empty
#print axioms RumorH1.Observe.section_10_1
#print axioms RumorH1.Universal.drift
#print axioms RumorH1.Universal.realize
#print axioms RumorH1.Universal.unit_word_general
#print axioms RumorH1.Universal.unit_history
#print axioms RumorH1.Universal.unit_word
#print axioms RumorH1.Universal.history_and_word
#print axioms RumorH1.Excursion.clear_word
#print axioms RumorH1.Excursion.no_formal_hit
#print axioms RumorH1.Grid.advance
#print axioms RumorH1.Grid.shift_I
#print axioms RumorH1.Grid.range_E
#print axioms RumorH1.Grid.match_bound
#print axioms RumorH1.Grid.bound_I
#print axioms RumorH1.Grid.same_I
#print axioms RumorH1.Grid.no_repeat
#print axioms RumorH1.Grid.denominator_bound
#print axioms RumorH1.Bands.cross
#print axioms RumorH1.Bands.reduce
#print axioms RumorH1.Bands.match_bounds
#print axioms RumorH1.Bands.spacing
#print axioms RumorH1.Bands.one_class
#print axioms RumorH1.Bands.selected
#print axioms RumorH1.Prices.peak_bound
#print axioms RumorH1.Prices.finite_bound
#print axioms RumorH1.Prices.local_bound
#print axioms RumorH1.Prices.mark_bound
#print axioms RumorH1.Rounding.step_B
#print axioms RumorH1.Rounding.range_step
#print axioms RumorH1.Rounding.closed
#print axioms RumorH1.Rounding.slope_open
#print axioms RumorH1.Rounding.rounding
#print axioms RumorH1.Rounding.edge_bound
#print axioms RumorH1.Rounding.unit_gap
#print axioms RumorH1.Rounding.no_multiple
#print axioms RumorH1.Distinct.injective_E
#print axioms RumorH1.Distinct.distinct_short
#print axioms RumorH1.Distinct.odd_part_bound
#print axioms RumorH1.Cutoff.match_cut
#print axioms RumorH1.Cutoff.small_dictionary
#print axioms RumorH1.Cutoff.gap_of_repeat
#print axioms RumorH1.Cutoff.gap_of_unit
#print axioms RumorH1.Cutoff.selected_cut
#print axioms RumorH1.BinaryCost.price
#print axioms RumorH1.BinaryCost.mass_bound
#print axioms RumorH1.BinaryCost.savings
#print axioms RumorH1.BinaryCost.total_mass
#print axioms RumorH1.BinaryCost.mem_binary
#print axioms RumorH1.BinaryCost.mass_subset
#print axioms RumorH1.BinaryCost.price_total
#print axioms RumorH1.BinaryCost.price_lower
