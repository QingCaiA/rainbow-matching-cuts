import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true

#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Matches
#print Rainbow.Routes.Adj
#print Rainbow.Stairs.Split
#print Rainbow.Stairs.Controlled
#print Rainbow.Stairs.Full.a
#print Rainbow.Stairs.Full.b
#print Rainbow.Stairs.Full.Target
#print Rainbow.Fans.a
#print Rainbow.Fans.b
#print Rainbow.Fans.Target
#print Rainbow.Fans.Estimate
#print Rainbow.Fans.Forced
#print Rainbow.Fans.Law
#print Rainbow.Fans.Arms
#print Rainbow.Fans.Fails
#check Rainbow.Cuts.merge_commute
#print axioms Rainbow.Cuts.merge_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_aux
#print axioms Rainbow.Cuts.grow_aux
#check Rainbow.Cuts.trim_aux
#print axioms Rainbow.Cuts.trim_aux
#check Rainbow.Cuts.reserve_aux
#print axioms Rainbow.Cuts.reserve_aux
#check Rainbow.Routes.exact_host
#print axioms Rainbow.Routes.exact_host
#check Rainbow.Routes.rename
#print axioms Rainbow.Routes.rename
#check Rainbow.Routes.base_host
#print axioms Rainbow.Routes.base_host
#check Rainbow.Routes.grow
#print axioms Rainbow.Routes.grow
#check Rainbow.Routes.every_order
#print axioms Rainbow.Routes.every_order
#check Rainbow.Routes.parameters
#print axioms Rainbow.Routes.parameters
#check Rainbow.Routes.universal_fence
#print axioms Rainbow.Routes.universal_fence
#check Rainbow.Routes.allowance_count
#print axioms Rainbow.Routes.allowance_count
#check Rainbow.Routes.credit_step
#print axioms Rainbow.Routes.credit_step
#check Rainbow.Routes.band
#print axioms Rainbow.Routes.band
#check Rainbow.Routes.trimmed_sum
#print axioms Rainbow.Routes.trimmed_sum
#check Rainbow.Routes.terminal
#print axioms Rainbow.Routes.terminal
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Fans.cons_mono
#print axioms Rainbow.Fans.cons_mono
#check Rainbow.Fans.layout
#print axioms Rainbow.Fans.layout
#check Rainbow.Fans.on_hub
#print axioms Rainbow.Fans.on_hub
#check Rainbow.Fans.spoke
#print axioms Rainbow.Fans.spoke
#check Rainbow.Fans.place_star
#print axioms Rainbow.Fans.place_star
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget
#check Rainbow.Crown.Clique.sub
#print axioms Rainbow.Crown.Clique.sub
#check Rainbow.Crown.edge_inside
#print axioms Rainbow.Crown.edge_inside
#check Rainbow.Crown.Clique.lower
#print axioms Rainbow.Crown.Clique.lower
#check Rainbow.Crown.local_degree
#print axioms Rainbow.Crown.local_degree
#check Rainbow.Crown.Pattern.light
#print axioms Rainbow.Crown.Pattern.light
#check Rainbow.Crown.Pattern.fibre
#print axioms Rainbow.Crown.Pattern.fibre
#check Rainbow.Crown.Pattern.inside_bound
#print axioms Rainbow.Crown.Pattern.inside_bound
#check Rainbow.Crown.Pattern.outside_bound
#print axioms Rainbow.Crown.Pattern.outside_bound
#check Rainbow.Crown.Fits.bound
#print axioms Rainbow.Crown.Fits.bound
#check Rainbow.Crown.Cut.pattern
#print axioms Rainbow.Crown.Cut.pattern
#check Rainbow.Crown.Feasible.bound
#print axioms Rainbow.Crown.Feasible.bound
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price
#check Rainbow.Fans.tri_mem
#print axioms Rainbow.Fans.tri_mem
#check Rainbow.Fans.tri_wood
#print axioms Rainbow.Fans.tri_wood
#check Rainbow.Fans.close_one
#print axioms Rainbow.Fans.close_one
#check Rainbow.Fans.many_agree
#print axioms Rainbow.Fans.many_agree
#check Rainbow.Fans.shrink
#print axioms Rainbow.Fans.shrink
#check Rainbow.Fans.common_rich
#print axioms Rainbow.Fans.common_rich
#check Rainbow.Fans.high_rows
#print axioms Rainbow.Fans.high_rows
#check Rainbow.Stairs.Full.ne
#print axioms Rainbow.Stairs.Full.ne
#check Rainbow.Stairs.Full.simple
#print axioms Rainbow.Stairs.Full.simple
#check Rainbow.Stairs.Full.full
#print axioms Rainbow.Stairs.Full.full
#check Rainbow.Stairs.Full.fifteen
#print axioms Rainbow.Stairs.Full.fifteen
#check Rainbow.Stairs.Full.sizes
#print axioms Rainbow.Stairs.Full.sizes
#check Rainbow.Stairs.Full.div_val
#print axioms Rainbow.Stairs.Full.div_val
#check Rainbow.Stairs.Full.exact
#print axioms Rainbow.Stairs.Full.exact
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss
#check Rainbow.Routes.missed
#print axioms Rainbow.Routes.missed
#check Rainbow.Routes.crossing
#print axioms Rainbow.Routes.crossing
#check Rainbow.Routes.alternative
#print axioms Rainbow.Routes.alternative
#check Rainbow.Layer.band_count
#print axioms Rainbow.Layer.band_count
#check Rainbow.Layer.crown_bands
#print axioms Rainbow.Layer.crown_bands
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Routes.narrow_of_failure
#print axioms Rainbow.Routes.narrow_of_failure
#check Rainbow.Routes.control_after
#print axioms Rainbow.Routes.control_after
#check Rainbow.Routes.force_block
#print axioms Rainbow.Routes.force_block
#check Rainbow.Routes.profile_bound
#print axioms Rainbow.Routes.profile_bound
#check Rainbow.Routes.bounded_mass
#print axioms Rainbow.Routes.bounded_mass
#check Rainbow.Fans.many_blocked
#print axioms Rainbow.Fans.many_blocked
#check Rainbow.Fans.max_degree
#print axioms Rainbow.Fans.max_degree
#check Rainbow.Fans.weighted_mass
#print axioms Rainbow.Fans.weighted_mass
#check Rainbow.Fans.degree_tail
#print axioms Rainbow.Fans.degree_tail
#check Rainbow.Fans.minimal
#print axioms Rainbow.Fans.minimal
#check Rainbow.Fans.small_from_square
#print axioms Rainbow.Fans.small_from_square
#check Rainbow.Fans.size_bound
#print axioms Rainbow.Fans.size_bound
#check Rainbow.Fans.exception_bill
#print axioms Rainbow.Fans.exception_bill
#check Rainbow.Routes.extend_paths
#print axioms Rainbow.Routes.extend_paths
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.scale_budget
#print axioms Rainbow.scale_budget
#check Rainbow.Fans.no_loop
#print axioms Rainbow.Fans.no_loop
#check Rainbow.Fans.simple
#print axioms Rainbow.Fans.simple
#check Rainbow.Fans.incidence
#print axioms Rainbow.Fans.incidence
#check Rainbow.Fans.sizes
#print axioms Rainbow.Fans.sizes
#check Rainbow.Fans.upper
#print axioms Rainbow.Fans.upper
#check Rainbow.Fans.group_mass
#print axioms Rainbow.Fans.group_mass
#check Rainbow.Fans.one_table
#print axioms Rainbow.Fans.one_table
#check Rainbow.Fans.interval
#print axioms Rainbow.Fans.interval
#check Rainbow.Fans.transfer
#print axioms Rainbow.Fans.transfer
#check Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#print axioms Rainbow.Routes.fenced_paint
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force
#check Rainbow.Routes.divisor_pos
#print axioms Rainbow.Routes.divisor_pos
#check Rainbow.Routes.simultaneous_budget
#print axioms Rainbow.Routes.simultaneous_budget
#check Rainbow.Routes.cube_fit
#print axioms Rainbow.Routes.cube_fit
#check Rainbow.Routes.robust_budget
#print axioms Rainbow.Routes.robust_budget
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold
#check Rainbow.Routes.forest_in_set
#print axioms Rainbow.Routes.forest_in_set
#check Rainbow.Routes.grove
#print axioms Rainbow.Routes.grove
#check Rainbow.Fans.counts
#print axioms Rainbow.Fans.counts
#check Rainbow.Fans.stop
#print axioms Rainbow.Fans.stop
#check Rainbow.Fans.freeze
#print axioms Rainbow.Fans.freeze
#check Rainbow.Fans.cluster_rows
#print axioms Rainbow.Fans.cluster_rows
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Routes.survives
#print axioms Rainbow.Routes.survives
#check Rainbow.Routes.masked_caps
#print axioms Rainbow.Routes.masked_caps
#check Rainbow.Routes.masked_loss
#print axioms Rainbow.Routes.masked_loss
#check Rainbow.Routes.resilient
#print axioms Rainbow.Routes.resilient
#check Rainbow.Routes.mem_internal
#print axioms Rainbow.Routes.mem_internal
#check Rainbow.Routes.side_end
#print axioms Rainbow.Routes.side_end
#check Rainbow.Routes.inks_size
#print axioms Rainbow.Routes.inks_size
#check Rainbow.Routes.join_sides
#print axioms Rainbow.Routes.join_sides
#check Rainbow.Stairs.flat_table
#print axioms Rainbow.Stairs.flat_table
#check Rainbow.Stairs.rich_set
#print axioms Rainbow.Stairs.rich_set
#check Rainbow.Stairs.forced
#print axioms Rainbow.Stairs.forced
#check Rainbow.Stairs.linear
#print axioms Rainbow.Stairs.linear
#check Rainbow.Diamond.int_log
#print axioms Rainbow.Diamond.int_log
#check Rainbow.Diamond.short_log
#print axioms Rainbow.Diamond.short_log
#check Rainbow.Diamond.room_cube
#print axioms Rainbow.Diamond.room_cube
#check Rainbow.Diamond.choose_probe
#print axioms Rainbow.Diamond.choose_probe
#check Rainbow.Diamond.probe_cost
#print axioms Rainbow.Diamond.probe_cost
#check Rainbow.ChainRate.square_parameters
#print axioms Rainbow.ChainRate.square_parameters
#check Rainbow.Stairs.symmetric
#print axioms Rainbow.Stairs.symmetric
#check Rainbow.Stairs.diag_count
#print axioms Rainbow.Stairs.diag_count
#check Rainbow.Stairs.rect_count
#print axioms Rainbow.Stairs.rect_count
#check Rainbow.Stairs.double
#print axioms Rainbow.Stairs.double
#check Rainbow.Stairs.matrix_mass
#print axioms Rainbow.Stairs.matrix_mass
#check Rainbow.Stairs.transfer_mass
#print axioms Rainbow.Stairs.transfer_mass
#check Rainbow.ModuleColor.parts
#print axioms Rainbow.ModuleColor.parts
#check Rainbow.module_realize
#print axioms Rainbow.module_realize
#check Rainbow.Routes.moment
#print axioms Rainbow.Routes.moment
#check Rainbow.Fans.enlarge
#print axioms Rainbow.Fans.enlarge
#check Rainbow.Fans.used
#print axioms Rainbow.Fans.used
#check Rainbow.Fans.excludes
#print axioms Rainbow.Fans.excludes
#check Rainbow.Fans.excludes_fixed
#print axioms Rainbow.Fans.excludes_fixed
#check Rainbow.Fans.rich_bill
#print axioms Rainbow.Fans.rich_bill
#check Rainbow.Fans.both_sides
#print axioms Rainbow.Fans.both_sides
#check Rainbow.Fans.level_limit
#print axioms Rainbow.Fans.level_limit
#check Rainbow.Fans.open_limit
#print axioms Rainbow.Fans.open_limit
#check Rainbow.Diamond.reserve
#print axioms Rainbow.Diamond.reserve
#check Rainbow.Diamond.give
#print axioms Rainbow.Diamond.give
#check Rainbow.Diamond.halving
#print axioms Rainbow.Diamond.halving
#check Rainbow.Diamond.schedule
#print axioms Rainbow.Diamond.schedule
#check Rainbow.Routes.routed_copy
#print axioms Rainbow.Routes.routed_copy
#check Rainbow.Routes.from_block
#print axioms Rainbow.Routes.from_block
#check Rainbow.Routes.subdivision_budget
#print axioms Rainbow.Routes.subdivision_budget
#check Rainbow.Routes.middle_of_obstruction
#print axioms Rainbow.Routes.middle_of_obstruction
#check Rainbow.Routes.middle
#print axioms Rainbow.Routes.middle
#check Rainbow.Routes.many_edges
#print axioms Rainbow.Routes.many_edges
#check Rainbow.Routes.complete_order
#print axioms Rainbow.Routes.complete_order
#check Rainbow.Routes.both_large
#print axioms Rainbow.Routes.both_large
#check Rainbow.Routes.light_at
#print axioms Rainbow.Routes.light_at
#check Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.unlisted
#check Rainbow.ChainRate.extend_packets
#print axioms Rainbow.ChainRate.extend_packets
#check Rainbow.ChainRate.plan
#print axioms Rainbow.ChainRate.plan
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing
#check Rainbow.Routes.routing
#print axioms Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#print axioms Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#print axioms Rainbow.Routes.overload
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.Fans.low_priority
#print axioms Rainbow.Fans.low_priority
#check Rainbow.Fans.priority_pivot
#print axioms Rainbow.Fans.priority_pivot
#check Rainbow.Fans.priority_block
#print axioms Rainbow.Fans.priority_block
#check Rainbow.Routes.residual
#print axioms Rainbow.Routes.residual
#check Rainbow.Routes.above_cap
#print axioms Rainbow.Routes.above_cap
#check Rainbow.Routes.profile_layers
#print axioms Rainbow.Routes.profile_layers
#check Rainbow.Crown.drawing
#print axioms Rainbow.Crown.drawing
#check Rainbow.Crown.Drawing.wood
#print axioms Rainbow.Crown.Drawing.wood
#check Rainbow.Crown.necessary
#print axioms Rainbow.Crown.necessary
#check Rainbow.Crown.Wood.peel
#print axioms Rainbow.Crown.Wood.peel
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize
#check Rainbow.Routes.Port.oriented_mass
#print axioms Rainbow.Routes.Port.oriented_mass
#check Rainbow.Routes.Port.tip_cost
#print axioms Rainbow.Routes.Port.tip_cost
#check Rainbow.Routes.Port.outside_sum
#print axioms Rainbow.Routes.Port.outside_sum
#check Rainbow.Routes.Port.fiber
#print axioms Rainbow.Routes.Port.fiber
#check Rainbow.Routes.Port.bounded.sub
#print axioms Rainbow.Routes.Port.bounded.sub
#check Rainbow.Routes.Port.ends
#print axioms Rainbow.Routes.Port.ends
#check Rainbow.Routes.Port.big_rows
#print axioms Rainbow.Routes.Port.big_rows
#check Rainbow.Routes.Port.fee
#print axioms Rainbow.Routes.Port.fee
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill
#check Rainbow.Routes.common_pool
#print axioms Rainbow.Routes.common_pool
#check Rainbow.Routes.dense_pool
#print axioms Rainbow.Routes.dense_pool
#check Rainbow.Routes.reservoir
#print axioms Rainbow.Routes.reservoir
#check Rainbow.Routes.live_reservoir
#print axioms Rainbow.Routes.live_reservoir
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low
#check Rainbow.Routes.flip
#print axioms Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#print axioms Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#print axioms Rainbow.Routes.off_rich
#check Rainbow.Stairs.part_total
#print axioms Rainbow.Stairs.part_total
#check Rainbow.Stairs.split_small
#print axioms Rainbow.Stairs.split_small
#check Rainbow.Stairs.sorted_rows
#print axioms Rainbow.Stairs.sorted_rows
#check Rainbow.Stairs.large_jobs
#print axioms Rainbow.Stairs.large_jobs
#check Rainbow.Stairs.sum_fin
#print axioms Rainbow.Stairs.sum_fin
#check Rainbow.Stairs.twice
#print axioms Rainbow.Stairs.twice
#check Rainbow.Stairs.row_len
#print axioms Rainbow.Stairs.row_len
#check Rainbow.Stairs.total_fee
#print axioms Rainbow.Stairs.total_fee
#check Rainbow.Stairs.schedule
#print axioms Rainbow.Stairs.schedule
#check Rainbow.ChainRate.regular
#print axioms Rainbow.ChainRate.regular
#check Rainbow.ChainRate.Regular.cube
#print axioms Rainbow.ChainRate.Regular.cube
#check Rainbow.ChainRate.Regular.log_bound
#print axioms Rainbow.ChainRate.Regular.log_bound
#check Rainbow.ChainRate.formula
#print axioms Rainbow.ChainRate.formula
#check Rainbow.ChainRate.Regular.one
#print axioms Rainbow.ChainRate.Regular.one
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Diamond.different
#print axioms Rainbow.Diamond.different
#check Rainbow.Diamond.cycle_inj
#print axioms Rainbow.Diamond.cycle_inj
#check Rainbow.Diamond.no_loop
#print axioms Rainbow.Diamond.no_loop
#check Rainbow.Diamond.simple
#print axioms Rainbow.Diamond.simple
#check Rainbow.Diamond.adjacency
#print axioms Rainbow.Diamond.adjacency
#check Rainbow.Diamond.sizes
#print axioms Rainbow.Diamond.sizes
#check Rainbow.Diamond.upper
#print axioms Rainbow.Diamond.upper
#check Rainbow.Diamond.ready_away
#print axioms Rainbow.Diamond.ready_away
#check Rainbow.Diamond.tree_symm
#print axioms Rainbow.Diamond.tree_symm
#check Rainbow.Diamond.tree_irrefl
#print axioms Rainbow.Diamond.tree_irrefl
#check Rainbow.Diamond.tree_thin
#print axioms Rainbow.Diamond.tree_thin
#check Rainbow.Diamond.from_frame
#print axioms Rainbow.Diamond.from_frame
#check Rainbow.Tuple.sorted_perm
#print axioms Rainbow.Tuple.sorted_perm
#check Rainbow.Realization.sparse_glue
#print axioms Rainbow.Realization.sparse_glue
#check Rainbow.Realization.spare
#print axioms Rainbow.Realization.spare
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both
#check Rainbow.Stairs.necessary
#print axioms Rainbow.Stairs.necessary
#check Rainbow.Stairs.upper
#print axioms Rainbow.Stairs.upper
#check Rainbow.Stairs.floor_degree
#print axioms Rainbow.Stairs.floor_degree
#check Rainbow.Stairs.complete_obstruction
#print axioms Rainbow.Stairs.complete_obstruction
#check Rainbow.Routes.spoke_peel
#print axioms Rainbow.Routes.spoke_peel
#check Rainbow.Routes.labelled_forest
#print axioms Rainbow.Routes.labelled_forest
#check Rainbow.Routes.spoke_grove
#print axioms Rainbow.Routes.spoke_grove
#check Rainbow.Tiers.append
#print axioms Rainbow.Tiers.append
#check Rainbow.Tiers.stack
#print axioms Rainbow.Tiers.stack
#check Rainbow.Tiers.universal_plan
#print axioms Rainbow.Tiers.universal_plan
#check Rainbow.Stairs.ranked
#print axioms Rainbow.Stairs.ranked
#check Rainbow.Stairs.controlled
#print axioms Rainbow.Stairs.controlled
#check Rainbow.Stairs.realise
#print axioms Rainbow.Stairs.realise
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star
#check Rainbow.Fans.star_join
#print axioms Rainbow.Fans.star_join
#check Rainbow.Stairs.square_bound
#print axioms Rainbow.Stairs.square_bound
#check Rainbow.Stairs.prefix_cut
#print axioms Rainbow.Stairs.prefix_cut
#check Rainbow.Stairs.two_terms
#print axioms Rainbow.Stairs.two_terms
#check Rainbow.Stairs.four_terms
#print axioms Rainbow.Stairs.four_terms
#check Rainbow.Stairs.remove_total
#print axioms Rainbow.Stairs.remove_total
#check Rainbow.Stairs.divide
#print axioms Rainbow.Stairs.divide
#check Rainbow.Fans.drop_cols
#print axioms Rainbow.Fans.drop_cols
#check Rainbow.Fans.agreement
#print axioms Rainbow.Fans.agreement
#check Rainbow.Fans.rectangle
#print axioms Rainbow.Fans.rectangle
#check Rainbow.Fans.near_rows
#print axioms Rainbow.Fans.near_rows
#check Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.realize_copy
#check Rainbow.Routes.place_available
#print axioms Rainbow.Routes.place_available
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.Crown.simultaneous
#print axioms Rainbow.Crown.simultaneous
#check Rainbow.Crown.log_upper
#print axioms Rainbow.Crown.log_upper
#check Rainbow.Crown.rate_gap
#print axioms Rainbow.Crown.rate_gap
#check Rainbow.Crown.LogUpper.below
#print axioms Rainbow.Crown.LogUpper.below
#check Rainbow.Crown.five_upper
#print axioms Rainbow.Crown.five_upper
#check Rainbow.Routes.weighted_cover
#print axioms Rainbow.Routes.weighted_cover
#check Rainbow.Routes.weighted_tail
#print axioms Rainbow.Routes.weighted_tail
#check Rainbow.Fans.exchange
#print axioms Rainbow.Fans.exchange
#check Rainbow.Fans.low_column
#print axioms Rainbow.Fans.low_column
#check Rainbow.Fans.pivot
#print axioms Rainbow.Fans.pivot
#check Rainbow.Fans.stuck_load
#print axioms Rainbow.Fans.stuck_load
#check Rainbow.ChainRate.width
#print axioms Rainbow.ChainRate.width

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
