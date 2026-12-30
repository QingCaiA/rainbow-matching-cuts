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
#print Rainbow.Pent.a
#print Rainbow.Pent.b
#print Rainbow.Pent.Target
#print Rainbow.Pent.Estimate
#print Rainbow.Pent.Forced
#print Rainbow.Pent.Law

-- Rainbow.Basic

-- Rainbow.Counts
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

-- Rainbow.Spines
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

-- Rainbow.Moment
#check Rainbow.Routes.moment
#print axioms Rainbow.Routes.moment

-- Rainbow.SpineDegree
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row

-- Rainbow.Tips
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

-- Rainbow.Outside
#check Rainbow.Routes.light_at
#print axioms Rainbow.Routes.light_at
#check Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.unlisted

-- Rainbow.Crossing
#check Rainbow.Routes.missed
#print axioms Rainbow.Routes.missed
#check Rainbow.Routes.crossing
#print axioms Rainbow.Routes.crossing
#check Rainbow.Routes.alternative
#print axioms Rainbow.Routes.alternative

-- Rainbow.Weighted
#check Rainbow.Routes.weighted_cover
#print axioms Rainbow.Routes.weighted_cover
#check Rainbow.Routes.weighted_tail
#print axioms Rainbow.Routes.weighted_tail

-- Rainbow.Allowances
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

-- Rainbow.Profile
#check Rainbow.Routes.residual
#print axioms Rainbow.Routes.residual
#check Rainbow.Routes.above_cap
#print axioms Rainbow.Routes.above_cap
#check Rainbow.Routes.profile_layers
#print axioms Rainbow.Routes.profile_layers

-- Rainbow.Estimate
#check Rainbow.Routes.profile_bound
#print axioms Rainbow.Routes.profile_bound
#check Rainbow.Routes.bounded_mass
#print axioms Rainbow.Routes.bounded_mass

-- Rainbow.Erasure
#check Rainbow.Routes.narrow_of_failure
#print axioms Rainbow.Routes.narrow_of_failure
#check Rainbow.Routes.control_after
#print axioms Rainbow.Routes.control_after
#check Rainbow.Routes.force_block
#print axioms Rainbow.Routes.force_block

-- Rainbow.Rich
#check Rainbow.Routes.flip
#print axioms Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#print axioms Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#print axioms Rainbow.Routes.off_rich

-- Rainbow.Holes
#check Rainbow.Routes.survives
#print axioms Rainbow.Routes.survives
#check Rainbow.Routes.masked_caps
#print axioms Rainbow.Routes.masked_caps
#check Rainbow.Routes.masked_loss
#print axioms Rainbow.Routes.masked_loss
#check Rainbow.Routes.resilient
#print axioms Rainbow.Routes.resilient

-- Rainbow.EmbedDefs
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

-- Rainbow.EmbedRings
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings

-- Rainbow.Embed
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

-- Rainbow.Trail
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

-- Rainbow.EmbedGraph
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

-- Rainbow.Star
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

-- Rainbow.Peel
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel

-- Rainbow.Return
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

-- Rainbow.Harmonic
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Rainbow.Delete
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

-- Rainbow.Finite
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

-- Rainbow.UpperPlan

-- Rainbow.UpperCuts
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

-- Rainbow.UpperSplit
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

-- Rainbow.UpperPotential
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- Rainbow.UpperGrowth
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

-- Rainbow.Upper
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper

-- Rainbow.Budget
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

-- Rainbow.Realize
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

-- Rainbow.Threshold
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

-- Rainbow.Graph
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

-- Rainbow.BookGraph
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

-- Rainbow.Packing
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing

-- Rainbow.Shield
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint

-- Rainbow.Rectangle
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill

-- Rainbow.Charges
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

-- Rainbow.Payments
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect

-- Rainbow.Paired
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired

-- Rainbow.Fence
#check Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#print axioms Rainbow.Routes.fenced_paint

-- Rainbow.AnyBudget
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Rainbow.Simultaneous
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous

-- Rainbow.FanBudget
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.scale_budget
#print axioms Rainbow.scale_budget

-- Rainbow.Allocation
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

-- Rainbow.PackingLaw
#check Rainbow.Routes.routing
#print axioms Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#print axioms Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#print axioms Rainbow.Routes.overload

-- Rainbow.Subdivide
#check Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.realize_copy
#check Rainbow.Routes.place_available
#print axioms Rainbow.Routes.place_available

-- Rainbow.Core

-- Rainbow.Pruning
#check Rainbow.Crown.Wood.peel
#print axioms Rainbow.Crown.Wood.peel

-- Rainbow.Projection
#check Rainbow.Crown.drawing
#print axioms Rainbow.Crown.drawing
#check Rainbow.Crown.Drawing.wood
#print axioms Rainbow.Crown.Drawing.wood
#check Rainbow.Crown.necessary
#print axioms Rainbow.Crown.necessary

-- Rainbow.Template

-- Rainbow.Partitions

-- Rainbow.Capacity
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

-- Rainbow.Scale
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

-- Rainbow.Bundle

-- Rainbow.Absorb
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

-- Rainbow.Rows

-- Rainbow.Stack
#check Rainbow.Tiers.append
#print axioms Rainbow.Tiers.append
#check Rainbow.Tiers.stack
#print axioms Rainbow.Tiers.stack
#check Rainbow.Tiers.universal_plan
#print axioms Rainbow.Tiers.universal_plan

-- Rainbow.Width
#check Rainbow.ChainRate.width
#print axioms Rainbow.ChainRate.width

-- Rainbow.PacketPlan
#check Rainbow.ChainRate.extend_packets
#print axioms Rainbow.ChainRate.extend_packets
#check Rainbow.ChainRate.plan
#print axioms Rainbow.ChainRate.plan

-- Rainbow.Spare
#check Rainbow.Realization.sparse_glue
#print axioms Rainbow.Realization.sparse_glue
#check Rainbow.Realization.spare
#print axioms Rainbow.Realization.spare

-- Rainbow.ModuleColor
#check Rainbow.ModuleColor.parts
#print axioms Rainbow.ModuleColor.parts
#check Rainbow.module_realize
#print axioms Rainbow.module_realize

-- Rainbow.Forcing
#check Rainbow.Routes.divisor_pos
#print axioms Rainbow.Routes.divisor_pos
#check Rainbow.Routes.simultaneous_budget
#print axioms Rainbow.Routes.simultaneous_budget
#check Rainbow.Routes.cube_fit
#print axioms Rainbow.Routes.cube_fit
#check Rainbow.Routes.robust_budget
#print axioms Rainbow.Routes.robust_budget

-- Rainbow.Orders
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

-- Rainbow.UpperTests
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

-- Rainbow.Grove
#check Rainbow.Routes.forest_in_set
#print axioms Rainbow.Routes.forest_in_set
#check Rainbow.Routes.grove
#print axioms Rainbow.Routes.grove

-- Rainbow.Extend
#check Rainbow.Routes.extend_paths
#print axioms Rainbow.Routes.extend_paths

-- Rainbow.SplitForest

-- Rainbow.Join
#check Rainbow.Routes.mem_internal
#print axioms Rainbow.Routes.mem_internal
#check Rainbow.Routes.side_end
#print axioms Rainbow.Routes.side_end
#check Rainbow.Routes.inks_size
#print axioms Rainbow.Routes.inks_size
#check Rainbow.Routes.join_sides
#print axioms Rainbow.Routes.join_sides

-- Rainbow.FiveClique
#check Rainbow.Pent.different
#print axioms Rainbow.Pent.different
#check Rainbow.Pent.cycle_inj
#print axioms Rainbow.Pent.cycle_inj
#check Rainbow.Pent.no_loop
#print axioms Rainbow.Pent.no_loop
#check Rainbow.Pent.simple
#print axioms Rainbow.Pent.simple
#check Rainbow.Pent.complete
#print axioms Rainbow.Pent.complete
#check Rainbow.Pent.sizes
#print axioms Rainbow.Pent.sizes
#check Rainbow.Pent.upper
#print axioms Rainbow.Pent.upper
#check Rainbow.Pent.tree_symm
#print axioms Rainbow.Pent.tree_symm
#check Rainbow.Pent.tree_irrefl
#print axioms Rainbow.Pent.tree_irrefl
#check Rainbow.Pent.tree_thin
#print axioms Rainbow.Pent.tree_thin
#check Rainbow.Pent.from_frame
#print axioms Rainbow.Pent.from_frame

-- Rainbow.Blueprint
#check Rainbow.Pent.index_unique
#print axioms Rainbow.Pent.index_unique
#check Rainbow.Pent.pattern_copy
#print axioms Rainbow.Pent.pattern_copy
#check Rainbow.Pent.three
#print axioms Rainbow.Pent.three
#check Rainbow.Pent.Fork.check
#print axioms Rainbow.Pent.Fork.check
#check Rainbow.Pent.Outer.check
#print axioms Rainbow.Pent.Outer.check

-- Rainbow.Spokes
#check Rainbow.Routes.spoke_peel
#print axioms Rainbow.Routes.spoke_peel
#check Rainbow.Routes.labelled_forest
#print axioms Rainbow.Routes.labelled_forest
#check Rainbow.Routes.spoke_grove
#print axioms Rainbow.Routes.spoke_grove

-- Rainbow.Shielded
#check Rainbow.Routes.Shielded.spoke_peel
#print axioms Rainbow.Routes.Shielded.spoke_peel
#check Rainbow.Routes.Shielded.labelled_forest
#print axioms Rainbow.Routes.Shielded.labelled_forest

-- Rainbow.Frames
#check Rainbow.Pent.outer_finish
#print axioms Rainbow.Pent.outer_finish
#check Rainbow.Pent.fork_finish
#print axioms Rainbow.Pent.fork_finish
#check Rainbow.Pent.along_sym
#print axioms Rainbow.Pent.along_sym
#check Rainbow.Pent.along_no
#print axioms Rainbow.Pent.along_no
#check Rainbow.Pent.along_thin
#print axioms Rainbow.Pent.along_thin
#check Rainbow.Pent.path_nodup
#print axioms Rainbow.Pent.path_nodup
#check Rainbow.Pent.chain_colors
#print axioms Rainbow.Pent.chain_colors

-- Rainbow.LeafCycle
#check Rainbow.Pent.leaf_cycle
#print axioms Rainbow.Pent.leaf_cycle

-- Rainbow.Reservoir
#check Rainbow.Routes.common_pool
#print axioms Rainbow.Routes.common_pool
#check Rainbow.Routes.dense_pool
#print axioms Rainbow.Routes.dense_pool
#check Rainbow.Routes.reservoir
#print axioms Rainbow.Routes.reservoir
#check Rainbow.Routes.live_reservoir
#print axioms Rainbow.Routes.live_reservoir

-- Rainbow.Records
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

-- Rainbow.Sieve
#check Rainbow.Routes.Port.csub
#print axioms Rainbow.Routes.Port.csub
#check Rainbow.Routes.Port.rec_mem
#print axioms Rainbow.Routes.Port.rec_mem
#check Rainbow.Routes.Port.by_second
#print axioms Rainbow.Routes.Port.by_second
#check Rainbow.Routes.Port.swept
#print axioms Rainbow.Routes.Port.swept
#check Rainbow.Routes.Port.sieve
#print axioms Rainbow.Routes.Port.sieve

-- Rainbow.RecordPool
#check Rainbow.Routes.Port.sparse_aux
#print axioms Rainbow.Routes.Port.sparse_aux
#check Rainbow.Routes.Port.thin_lights
#print axioms Rainbow.Routes.Port.thin_lights
#check Rainbow.Routes.Port.expense
#print axioms Rainbow.Routes.Port.expense
#check Rainbow.Routes.Port.rich_rows
#print axioms Rainbow.Routes.Port.rich_rows
#check Rainbow.Routes.Port.obtain_pool
#print axioms Rainbow.Routes.Port.obtain_pool

-- Rainbow.ColumnMatch
#check Rainbow.Pent.unions
#print axioms Rainbow.Pent.unions
#check Rainbow.Pent.cutoff_rows
#print axioms Rainbow.Pent.cutoff_rows
#check Rainbow.Pent.align
#print axioms Rainbow.Pent.align

-- Rainbow.ForkJoin
#check Rainbow.Pent.fork
#print axioms Rainbow.Pent.fork
#check Rainbow.Pent.junction
#print axioms Rainbow.Pent.junction
#check Rainbow.Pent.dichotomy
#print axioms Rainbow.Pent.dichotomy

-- Rainbow.ColumnRoute
#check Rainbow.Pent.from_columns
#print axioms Rainbow.Pent.from_columns
#check Rainbow.Pent.route_switch
#print axioms Rainbow.Pent.route_switch

-- Rainbow.RecordCaps
#check Rainbow.Routes.Port.bounds
#print axioms Rainbow.Routes.Port.bounds
#check Rainbow.Routes.Port.lifted
#print axioms Rainbow.Routes.Port.lifted
#check Rainbow.Routes.Port.marked
#print axioms Rainbow.Routes.Port.marked
#check Rainbow.Routes.Port.small_loss
#print axioms Rainbow.Routes.Port.small_loss
#check Rainbow.Routes.Port.diag_loss
#print axioms Rainbow.Routes.Port.diag_loss
#check Rainbow.Routes.Port.two_projections
#print axioms Rainbow.Routes.Port.two_projections

-- Rainbow.Medium
#check Rainbow.Pent.sparse_first
#print axioms Rainbow.Pent.sparse_first
#check Rainbow.Pent.all_rich
#print axioms Rainbow.Pent.all_rich
#check Rainbow.Pent.medium_pool
#print axioms Rainbow.Pent.medium_pool
#check Rainbow.Pent.medium
#print axioms Rainbow.Pent.medium

-- Rainbow.Twins
#check Rainbow.Pent.Same.refl
#print axioms Rainbow.Pent.Same.refl
#check Rainbow.Pent.Same.rev
#print axioms Rainbow.Pent.Same.rev
#check Rainbow.Pent.Same.comp
#print axioms Rainbow.Pent.Same.comp
#check Rainbow.Pent.not_same
#print axioms Rainbow.Pent.not_same
#check Rainbow.Pent.class_degree
#print axioms Rainbow.Pent.class_degree
#check Rainbow.Pent.class_cap
#print axioms Rainbow.Pent.class_cap
#check Rainbow.Pent.heavy_row
#print axioms Rainbow.Pent.heavy_row
#check Rainbow.Pent.cluster
#print axioms Rainbow.Pent.cluster

-- Rainbow.BigHub
#check Rainbow.Pent.HubData.hz
#print axioms Rainbow.Pent.HubData.hz
#check Rainbow.Pent.HubData.sub
#print axioms Rainbow.Pent.HubData.sub
#check Rainbow.Pent.HubData.numZ
#print axioms Rainbow.Pent.HubData.numZ
#check Rainbow.Pent.HubData.widthZ
#print axioms Rainbow.Pent.HubData.widthZ
#check Rainbow.Pent.HubData.spare
#print axioms Rainbow.Pent.HubData.spare
#check Rainbow.Pent.HubData.few
#print axioms Rainbow.Pent.HubData.few
#check Rainbow.Pent.HubData.small
#print axioms Rainbow.Pent.HubData.small
#check Rainbow.Pent.HubData.by_z
#print axioms Rainbow.Pent.HubData.by_z
#check Rainbow.Pent.HubData.dominant
#print axioms Rainbow.Pent.HubData.dominant

-- Rainbow.FarRows
#check Rainbow.Pent.line_size
#print axioms Rainbow.Pent.line_size
#check Rainbow.Pent.HubData.scale_hi
#print axioms Rainbow.Pent.HubData.scale_hi
#check Rainbow.Pent.HubData.scale_lo
#print axioms Rainbow.Pent.HubData.scale_lo
#check Rainbow.Pent.HubData.is_dark
#print axioms Rainbow.Pent.HubData.is_dark
#check Rainbow.Pent.HubData.dark_charge
#print axioms Rainbow.Pent.HubData.dark_charge
#check Rainbow.Pent.HubData.levy_le
#print axioms Rainbow.Pent.HubData.levy_le

-- Rainbow.BothEnds
#check Rainbow.Pent.via
#print axioms Rainbow.Pent.via
#check Rainbow.Pent.tagged
#print axioms Rainbow.Pent.tagged
#check Rainbow.Pent.tall
#print axioms Rainbow.Pent.tall
#check Rainbow.Pent.weigh
#print axioms Rainbow.Pent.weigh
#check Rainbow.Pent.small_row
#print axioms Rainbow.Pent.small_row
#check Rainbow.Pent.double_diag
#print axioms Rainbow.Pent.double_diag

-- Rainbow.LayerSieve
#check Rainbow.Pent.Band.down
#print axioms Rainbow.Pent.Band.down
#check Rainbow.Pent.charge
#print axioms Rainbow.Pent.charge
#check Rainbow.Pent.screened
#print axioms Rainbow.Pent.screened

-- Rainbow.Internal
#check Rainbow.Pent.price
#print axioms Rainbow.Pent.price
#check Rainbow.Pent.band_end
#print axioms Rainbow.Pent.band_end
#check Rainbow.Pent.band_half
#print axioms Rainbow.Pent.band_half
#check Rainbow.Pent.band_bound
#print axioms Rainbow.Pent.band_bound

-- Rainbow.DegreeBands
#check Rainbow.Layer.band_count
#print axioms Rainbow.Layer.band_count
#check Rainbow.Layer.crown_bands
#print axioms Rainbow.Layer.crown_bands

-- Rainbow.SumBands
#check Rainbow.Pent.clips
#print axioms Rainbow.Pent.clips
#check Rainbow.Pent.all_bands
#print axioms Rainbow.Pent.all_bands

-- Rainbow.ClipTip
#check Rainbow.Pent.conflict_count
#print axioms Rainbow.Pent.conflict_count
#check Rainbow.Pent.capacity
#print axioms Rainbow.Pent.capacity
#check Rainbow.Pent.ceiling
#print axioms Rainbow.Pent.ceiling
#check Rainbow.Pent.HubData.no_entry
#print axioms Rainbow.Pent.HubData.no_entry
#check Rainbow.Pent.HubData.little
#print axioms Rainbow.Pent.HubData.little
#check Rainbow.Pent.HubData.few_top
#print axioms Rainbow.Pent.HubData.few_top
#check Rainbow.Pent.HubData.truncate
#print axioms Rainbow.Pent.HubData.truncate

-- Rainbow.Selector
#check Rainbow.Pent.HubData.many_clean
#print axioms Rainbow.Pent.HubData.many_clean
#check Rainbow.Pent.HubData.choose_pair
#print axioms Rainbow.Pent.HubData.choose_pair

-- Rainbow.Attach
#check Rainbow.Pent.HubData.attach
#print axioms Rainbow.Pent.HubData.attach
#check Rainbow.Pent.HubData.two_arms
#print axioms Rainbow.Pent.HubData.two_arms

-- Rainbow.ThreeSpokes
#check Rainbow.Pent.separated_sym
#print axioms Rainbow.Pent.separated_sym
#check Rainbow.Pent.HubData.three_spokes
#print axioms Rainbow.Pent.HubData.three_spokes

-- Rainbow.OutsideMass
#check Rainbow.Pent.HubData.support_limit
#print axioms Rainbow.Pent.HubData.support_limit
#check Rainbow.Pent.HubData.outside_mass
#print axioms Rainbow.Pent.HubData.outside_mass

-- Rainbow.Ordered
#check Rainbow.Pent.reserve
#print axioms Rainbow.Pent.reserve
#check Rainbow.Pent.give
#print axioms Rainbow.Pent.give
#check Rainbow.Pent.halving
#print axioms Rainbow.Pent.halving
#check Rainbow.Pent.schedule
#print axioms Rainbow.Pent.schedule

-- Rainbow.LogSizes
#check Rainbow.ChainRate.square_parameters
#print axioms Rainbow.ChainRate.square_parameters

-- Rainbow.LogBudget
#check Rainbow.Pent.int_log
#print axioms Rainbow.Pent.int_log
#check Rainbow.Pent.short_log
#print axioms Rainbow.Pent.short_log
#check Rainbow.Pent.room_cube
#print axioms Rainbow.Pent.room_cube
#check Rainbow.Pent.choose_probe
#print axioms Rainbow.Pent.choose_probe
#check Rainbow.Pent.probe_cost
#print axioms Rainbow.Pent.probe_cost

-- Rainbow.Passage
#check Rainbow.Pent.group_mass
#print axioms Rainbow.Pent.group_mass
#check Rainbow.Pent.one_table
#print axioms Rainbow.Pent.one_table
#check Rainbow.Pent.interval
#print axioms Rainbow.Pent.interval
#check Rainbow.Pent.transfer
#print axioms Rainbow.Pent.transfer

-- Rainbow.WholeMass
#check Rainbow.Pent.oriented_fraction
#print axioms Rainbow.Pent.oriented_fraction
#check Rainbow.Pent.HubData.dark_mass
#print axioms Rainbow.Pent.HubData.dark_mass
#check Rainbow.Pent.HubData.combined
#print axioms Rainbow.Pent.HubData.combined

-- Rainbow.Exact
#check Rainbow.Pent.basis_bound
#print axioms Rainbow.Pent.basis_bound
#check Rainbow.Pent.total_bound
#print axioms Rainbow.Pent.total_bound
#check Rainbow.Pent.finite_estimate
#print axioms Rainbow.Pent.finite_estimate
#check Rainbow.Pent.exact_order
#print axioms Rainbow.Pent.exact_order
#check Rainbow.Pent.numbered
#print axioms Rainbow.Pent.numbered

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
