import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true

#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.nbr
#print Rainbow.Caps
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.ChainRate.loose
#print Rainbow.Nested.ExactStart
#print Rainbow.Nested.toll
#print Rainbow.Long.Run
#print Rainbow.Long.Supply
#print Rainbow.Long.Port
#print Rainbow.Long.Fans
#print Rainbow.Long.rowsOver
#print Rainbow.Long.Gate
#print Rainbow.Cascade.power
#print Rainbow.Cascade.Widths
#print Rainbow.Cascade.Live
#print Rainbow.Cascade.Bands
#print Rainbow.Cascade.Ledger
#print Rainbow.Cascade.AtMost
#print Rainbow.Ascend.Below
#print Rainbow.Ascend.ht
#print Rainbow.Ascend.Wall
#print Rainbow.Ascend.Link
#print Rainbow.Ascend.Hot
#print Rainbow.Ascend.Team
#print Rainbow.Ascend.factor
#print Rainbow.Ascend.loss7
#print Rainbow.Ascend.loss8
#check Rainbow.Nested.repeatCost
#print axioms Rainbow.Nested.repeatCost
#check Rainbow.Nested.alignAt
#print axioms Rainbow.Nested.alignAt
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Layer.bands
#print axioms Rainbow.Layer.bands
#check Rainbow.Cascade.bank
#print axioms Rainbow.Cascade.bank
#check Rainbow.Cascade.payments
#print axioms Rainbow.Cascade.payments
#check Rainbow.choose_block
#print axioms Rainbow.choose_block
#check Rainbow.Long.Legal.flip
#print axioms Rainbow.Long.Legal.flip
#check Rainbow.Long.stepEdge
#print axioms Rainbow.Long.stepEdge
#check Rainbow.Bouquets.mono
#print axioms Rainbow.Bouquets.mono
#check Rainbow.petal_card
#print axioms Rainbow.petal_card
#check Rainbow.Bouquets.info
#print axioms Rainbow.Bouquets.info
#check Rainbow.Bouquets.cyclic
#print axioms Rainbow.Bouquets.cyclic
#check Rainbow.Bouquets.oriented
#print axioms Rainbow.Bouquets.oriented
#check Rainbow.glue_injection
#print axioms Rainbow.glue_injection
#check Rainbow.glue_maps
#print axioms Rainbow.glue_maps
#check Rainbow.extend_petal
#print axioms Rainbow.extend_petal
#check Rainbow.Bouquets.extend
#print axioms Rainbow.Bouquets.extend
#check Rainbow.place_bouquets
#print axioms Rainbow.place_bouquets
#check Rainbow.two_petals
#print axioms Rainbow.two_petals
#check Rainbow.separated_petals
#print axioms Rainbow.separated_petals
#check Rainbow.bridged_rings
#print axioms Rainbow.bridged_rings
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_strong
#print axioms Rainbow.eventual_strong
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.Ascend.clash7
#print axioms Rainbow.Ascend.clash7
#check Rainbow.Ascend.clash8
#print axioms Rainbow.Ascend.clash8
#check Rainbow.ChainRate.cross_find
#print axioms Rainbow.ChainRate.cross_find
#check Rainbow.ChainRate.disagree
#print axioms Rainbow.ChainRate.disagree
#check Rainbow.Long.surround
#print axioms Rainbow.Long.surround
#check Rainbow.Long.shared
#print axioms Rainbow.Long.shared
#check Rainbow.Long.singletonMap
#print axioms Rainbow.Long.singletonMap
#check Rainbow.Long.common
#print axioms Rainbow.Long.common
#check Rainbow.Long.compareAt
#print axioms Rainbow.Long.compareAt
#check Rainbow.Long.excluded
#print axioms Rainbow.Long.excluded
#check Rainbow.Nested.meet
#print axioms Rainbow.Nested.meet
#check Rainbow.Nested.noClean
#print axioms Rainbow.Nested.noClean
#check Rainbow.bridge_bad
#print axioms Rainbow.bridge_bad
#check Rainbow.Nested.Few.add
#print axioms Rainbow.Nested.Few.add
#check Rainbow.Nested.Few.imp
#print axioms Rainbow.Nested.Few.imp
#check Rainbow.Nested.Few.bound
#print axioms Rainbow.Nested.Few.bound
#check Rainbow.Nested.Few.swap
#print axioms Rainbow.Nested.Few.swap
#check Rainbow.Nested.rows
#print axioms Rainbow.Nested.rows
#check Rainbow.Nested.MapCap.rest
#print axioms Rainbow.Nested.MapCap.rest
#check Rainbow.Nested.liftPairs
#print axioms Rainbow.Nested.liftPairs
#check Rainbow.Nested.mentionsSum
#print axioms Rainbow.Nested.mentionsSum
#check Rainbow.Nested.mutualCost
#print axioms Rainbow.Nested.mutualCost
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
#check Rainbow.Ascend.ninth_pow
#print axioms Rainbow.Ascend.ninth_pow
#check Rainbow.Ascend.tenth_eq
#print axioms Rainbow.Ascend.tenth_eq
#check Rainbow.Ascend.rounding8
#print axioms Rainbow.Ascend.rounding8
#check Rainbow.Ascend.vector7
#print axioms Rainbow.Ascend.vector7
#check Rainbow.Ascend.seven_order
#print axioms Rainbow.Ascend.seven_order
#check Rainbow.Ascend.vector8
#print axioms Rainbow.Ascend.vector8
#check Rainbow.Ascend.eight_order
#print axioms Rainbow.Ascend.eight_order
#check Rainbow.Ascend.slower
#print axioms Rainbow.Ascend.slower
#check Rainbow.Ascend.drops
#print axioms Rainbow.Ascend.drops
#check Rainbow.Layer.cross_square
#print axioms Rainbow.Layer.cross_square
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
#check Rainbow.Long.Gate.cut
#print axioms Rainbow.Long.Gate.cut
#check Rainbow.Long.blockCost
#print axioms Rainbow.Long.blockCost
#check Rainbow.Long.bounded
#print axioms Rainbow.Long.bounded
#check Rainbow.Long.push
#print axioms Rainbow.Long.push
#check Rainbow.Long.trap
#print axioms Rainbow.Long.trap
#check Rainbow.Long.strong15
#print axioms Rainbow.Long.strong15
#check Rainbow.Long.stops
#print axioms Rainbow.Long.stops
#check Rainbow.Long.longer
#print axioms Rainbow.Long.longer
#check Rainbow.Long.Stop.hit
#print axioms Rainbow.Long.Stop.hit
#check Rainbow.Long.deepPair
#print axioms Rainbow.Long.deepPair
#check Rainbow.Long.turn
#print axioms Rainbow.Long.turn
#check Rainbow.Long.direct
#print axioms Rainbow.Long.direct
#check Rainbow.Long.fixedRanks
#print axioms Rainbow.Long.fixedRanks
#check Rainbow.Nested.finishLink
#print axioms Rainbow.Nested.finishLink
#check Rainbow.Nested.discord
#print axioms Rainbow.Nested.discord
#check Rainbow.Nested.copyRow
#print axioms Rainbow.Nested.copyRow
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover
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
#check Rainbow.Layer.bad_total
#print axioms Rainbow.Layer.bad_total
#check Rainbow.Layer.spill_bound
#print axioms Rainbow.Layer.spill_bound
#check Rainbow.Layer.energy
#print axioms Rainbow.Layer.energy
#check Rainbow.ChainRate.almost_same
#print axioms Rainbow.ChainRate.almost_same
#check Rainbow.ChainRate.exchange
#print axioms Rainbow.ChainRate.exchange
#check Rainbow.ChainRate.chain_member
#print axioms Rainbow.ChainRate.chain_member
#check Rainbow.ChainRate.base_mem
#print axioms Rainbow.ChainRate.base_mem
#check Rainbow.ChainRate.base_info
#print axioms Rainbow.ChainRate.base_info
#check Rainbow.ChainRate.Petals.general
#print axioms Rainbow.ChainRate.Petals.general
#check Rainbow.ChainRate.Petals.place
#print axioms Rainbow.ChainRate.Petals.place
#check Rainbow.ChainRate.place_family
#print axioms Rainbow.ChainRate.place_family
#check Rainbow.ChainRate.contains_chain
#print axioms Rainbow.ChainRate.contains_chain
#check Rainbow.Long.brief
#print axioms Rainbow.Long.brief
#check Rainbow.Long.fence
#print axioms Rainbow.Long.fence
#check Rainbow.Long.gates6
#print axioms Rainbow.Long.gates6
#check Rainbow.Long.leftover6
#print axioms Rainbow.Long.leftover6
#check Rainbow.Long.swarm6
#print axioms Rainbow.Long.swarm6
#check Rainbow.Layer.finish
#print axioms Rainbow.Layer.finish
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
#check Rainbow.Long.force5
#print axioms Rainbow.Long.force5
#check Rainbow.Long.vector5
#print axioms Rainbow.Long.vector5
#check Rainbow.Long.five_order
#print axioms Rainbow.Long.five_order
#check Rainbow.Nested.sparse
#print axioms Rainbow.Nested.sparse
#check Rainbow.Nested.forceMany
#print axioms Rainbow.Nested.forceMany
#check Rainbow.Nested.forceAt
#print axioms Rainbow.Nested.forceAt
#check Rainbow.ChainRate.Sizes.restrict
#print axioms Rainbow.ChainRate.Sizes.restrict
#check Rainbow.ChainRate.forcing
#print axioms Rainbow.ChainRate.forcing
#check Rainbow.ChainRate.three_colours
#print axioms Rainbow.ChainRate.three_colours
#check Rainbow.ChainRate.rigid
#print axioms Rainbow.ChainRate.rigid
#check Rainbow.ChainRate.rim
#print axioms Rainbow.ChainRate.rim
#check Rainbow.ChainRate.close_fork
#print axioms Rainbow.ChainRate.close_fork
#check Rainbow.Ascend.fourFunds
#print axioms Rainbow.Ascend.fourFunds
#check Rainbow.Ascend.bounded4
#print axioms Rainbow.Ascend.bounded4
#check Rainbow.Ascend.balance
#print axioms Rainbow.Ascend.balance
#check Rainbow.Ascend.swarm4
#print axioms Rainbow.Ascend.swarm4
#check Rainbow.Ascend.noted
#print axioms Rainbow.Ascend.noted
#check Rainbow.Ascend.excess
#print axioms Rainbow.Ascend.excess
#check Rainbow.Ascend.anchor
#print axioms Rainbow.Ascend.anchor
#check Rainbow.mentions_total
#print axioms Rainbow.mentions_total
#check Rainbow.rare
#print axioms Rainbow.rare
#check Rainbow.frequent_card
#print axioms Rainbow.frequent_card
#check Rainbow.light
#print axioms Rainbow.light
#check Rainbow.heavy_mass
#print axioms Rainbow.heavy_mass
#check Rainbow.row_sum_le
#print axioms Rainbow.row_sum_le
#check Rainbow.centres
#print axioms Rainbow.centres
#check Rainbow.ForestOver.bounds
#print axioms Rainbow.ForestOver.bounds
#check Rainbow.ForestOver.orient
#print axioms Rainbow.ForestOver.orient
#check Rainbow.fringe_layers
#print axioms Rainbow.fringe_layers
#check Rainbow.Long.fund
#print axioms Rainbow.Long.fund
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
#check Rainbow.Long.ground
#print axioms Rainbow.Long.ground
#check Rainbow.mem_ends
#print axioms Rainbow.mem_ends
#check Rainbow.EndPath.close
#print axioms Rainbow.EndPath.close
#check Rainbow.end_step
#print axioms Rainbow.end_step
#check Rainbow.thin_bound
#print axioms Rainbow.thin_bound
#check Rainbow.guards
#print axioms Rainbow.guards
#check Rainbow.log_increment
#print axioms Rainbow.log_increment
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Ascend.Below.inc
#print axioms Rainbow.Ascend.Below.inc
#check Rainbow.Ascend.ranks
#print axioms Rainbow.Ascend.ranks
#check Rainbow.Ascend.rowSupply
#print axioms Rainbow.Ascend.rowSupply
#check Rainbow.Ascend.closeRun
#print axioms Rainbow.Ascend.closeRun
#check Rainbow.Ascend.summit
#print axioms Rainbow.Ascend.summit
#check Rainbow.Ascend.walls
#print axioms Rainbow.Ascend.walls
#check Rainbow.Ascend.Wall.hit
#print axioms Rainbow.Ascend.Wall.hit
#check Rainbow.Ascend.lists
#print axioms Rainbow.Ascend.lists
#check Rainbow.Long.hierarchy
#print axioms Rainbow.Long.hierarchy
#check Rainbow.Petals.mentions_total
#print axioms Rainbow.Petals.mentions_total
#check Rainbow.Petals.rare
#print axioms Rainbow.Petals.rare
#check Rainbow.Petals.frequent_card
#print axioms Rainbow.Petals.frequent_card
#check Rainbow.Petals.rare_union
#print axioms Rainbow.Petals.rare_union
#check Rainbow.Cascade.front_le
#print axioms Rainbow.Cascade.front_le
#check Rainbow.Cascade.indexSet
#print axioms Rainbow.Cascade.indexSet
#check Rainbow.Cascade.Live.flip
#print axioms Rainbow.Cascade.Live.flip
#check Rainbow.Cascade.baseSize
#print axioms Rainbow.Cascade.baseSize
#check Rainbow.Cascade.centre
#print axioms Rainbow.Cascade.centre
#check Rainbow.Nested.root_mem
#print axioms Rainbow.Nested.root_mem
#check Rainbow.Nested.supply
#print axioms Rainbow.Nested.supply
#check Rainbow.Nested.barriers
#print axioms Rainbow.Nested.barriers
#check Rainbow.Long.front
#print axioms Rainbow.Long.front
#check Rainbow.Long.label
#print axioms Rainbow.Long.label
#check Rainbow.Long.copy
#print axioms Rainbow.Long.copy
#check Rainbow.Cascade.addPoint
#print axioms Rainbow.Cascade.addPoint
#check Rainbow.Cascade.build
#print axioms Rainbow.Cascade.build
#check Rainbow.Cascade.rows
#print axioms Rainbow.Cascade.rows
#check Rainbow.Cascade.batch
#print axioms Rainbow.Cascade.batch
#check Rainbow.Cascade.openBank
#print axioms Rainbow.Cascade.openBank
#check Rainbow.Long.level_lt
#print axioms Rainbow.Long.level_lt
#check Rainbow.Long.level_pos
#print axioms Rainbow.Long.level_pos
#check Rainbow.Long.gates
#print axioms Rainbow.Long.gates
#check Rainbow.Long.obstruction6
#print axioms Rainbow.Long.obstruction6
#check Rainbow.Long.design6
#print axioms Rainbow.Long.design6
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists
#check Rainbow.Layer.load_flip
#print axioms Rainbow.Layer.load_flip
#check Rainbow.Layer.charge_flip
#print axioms Rainbow.Layer.charge_flip
#check Rainbow.Layer.Links.dest
#print axioms Rainbow.Layer.Links.dest
#check Rainbow.Layer.Links.size
#print axioms Rainbow.Layer.Links.size
#check Rainbow.Layer.Links.total
#print axioms Rainbow.Layer.Links.total
#check Rainbow.Layer.Links.cap
#print axioms Rainbow.Layer.Links.cap
#check Rainbow.Layer.Links.floor_bound
#print axioms Rainbow.Layer.Links.floor_bound
#check Rainbow.Layer.Links.cap_all
#print axioms Rainbow.Layer.Links.cap_all
#check Rainbow.Layer.local_square
#print axioms Rainbow.Layer.local_square
#check Rainbow.Nested.orient
#print axioms Rainbow.Nested.orient
#check Rainbow.Nested.lowIncidence
#print axioms Rainbow.Nested.lowIncidence
#check Rainbow.Nested.flip
#print axioms Rainbow.Nested.flip
#check Rainbow.Nested.esym
#print axioms Rainbow.Nested.esym
#check Rainbow.Nested.keep
#print axioms Rainbow.Nested.keep
#check Rainbow.Nested.stepMark
#print axioms Rainbow.Nested.stepMark
#check Rainbow.Nested.mass_step
#print axioms Rainbow.Nested.mass_step
#check Rainbow.Layer.reduced
#print axioms Rainbow.Layer.reduced
#check Rainbow.Layer.lists_mass
#print axioms Rainbow.Layer.lists_mass
#check Rainbow.Long.bothStops
#print axioms Rainbow.Long.bothStops
#check Rainbow.Long.matched
#print axioms Rainbow.Long.matched
#check Rainbow.Long.majority
#print axioms Rainbow.Long.majority
#check Rainbow.Long.apart
#print axioms Rainbow.Long.apart
#check Rainbow.Layer.slice_card
#print axioms Rainbow.Layer.slice_card
#check Rainbow.ModuleColor.parts
#print axioms Rainbow.ModuleColor.parts
#check Rainbow.module_realize
#print axioms Rainbow.module_realize
#check Rainbow.Nested.cert
#print axioms Rainbow.Nested.cert
#check Rainbow.Nested.transfer
#print axioms Rainbow.Nested.transfer
#check Rainbow.Nested.place
#print axioms Rainbow.Nested.place
#check Rainbow.Nested.embed
#print axioms Rainbow.Nested.embed
#check Rainbow.Layer.visible_sub
#print axioms Rainbow.Layer.visible_sub
#check Rainbow.Layer.observer_bound
#print axioms Rainbow.Layer.observer_bound
#check Rainbow.Nested.charge
#print axioms Rainbow.Nested.charge
#check Rainbow.Nested.Walls.eq
#print axioms Rainbow.Nested.Walls.eq
#check Rainbow.Nested.byRow
#print axioms Rainbow.Nested.byRow
#check Rainbow.Nested.Few.weaken
#print axioms Rainbow.Nested.Few.weaken
#check Rainbow.Nested.obstruction
#print axioms Rainbow.Nested.obstruction
#check Rainbow.Nested.design
#print axioms Rainbow.Nested.design
#check Rainbow.Nested.rounding
#print axioms Rainbow.Nested.rounding
#check Rainbow.Nested.vector
#print axioms Rainbow.Nested.vector
#check Rainbow.Nested.four_order
#print axioms Rainbow.Nested.four_order
#check Rainbow.Long.seventh_pow
#print axioms Rainbow.Long.seventh_pow
#check Rainbow.Long.eighth_eq
#print axioms Rainbow.Long.eighth_eq
#check Rainbow.Long.seventh_one
#print axioms Rainbow.Long.seventh_one
#check Rainbow.Long.marked6
#print axioms Rainbow.Long.marked6
#check Rainbow.Long.universal6
#print axioms Rainbow.Long.universal6
#check Rainbow.Long.upper6
#print axioms Rainbow.Long.upper6
#check Rainbow.Long.rounding6
#print axioms Rainbow.Long.rounding6
#check Rainbow.Long.vector6
#print axioms Rainbow.Long.vector6
#check Rainbow.Long.six_order
#print axioms Rainbow.Long.six_order
#check Rainbow.Long.leftover
#print axioms Rainbow.Long.leftover
#check Rainbow.Long.swarm
#print axioms Rainbow.Long.swarm
#check Rainbow.Long.listed
#print axioms Rainbow.Long.listed
#check Rainbow.Long.overflow
#print axioms Rainbow.Long.overflow
#check Rainbow.ChainRate.extend_packets
#print axioms Rainbow.ChainRate.extend_packets
#check Rainbow.ChainRate.plan
#print axioms Rainbow.ChainRate.plan
#check Rainbow.Nested.initial
#print axioms Rainbow.Nested.initial
#check Rainbow.Nested.paint
#print axioms Rainbow.Nested.paint
#check Rainbow.Long.setup
#print axioms Rainbow.Long.setup
#check Rainbow.Long.paint6
#print axioms Rainbow.Long.paint6
#check Rainbow.ChainRate.parameters
#print axioms Rainbow.ChainRate.parameters
#check Rainbow.Ascend.Link.flip
#print axioms Rainbow.Ascend.Link.flip
#check Rainbow.Ascend.Link.up
#print axioms Rainbow.Ascend.Link.up
#check Rainbow.Ascend.linkTwo
#print axioms Rainbow.Ascend.linkTwo
#check Rainbow.Ascend.linkThree
#print axioms Rainbow.Ascend.linkThree
#check Rainbow.Ascend.Near.ne
#print axioms Rainbow.Ascend.Near.ne
#check Rainbow.Ascend.incompatibleUp
#print axioms Rainbow.Ascend.incompatibleUp
#check Rainbow.Ascend.incompatible
#print axioms Rainbow.Ascend.incompatible
#check Rainbow.Nested.bill_next
#print axioms Rainbow.Nested.bill_next
#check Rainbow.Nested.units
#print axioms Rainbow.Nested.units
#check Rainbow.Nested.addRows
#print axioms Rainbow.Nested.addRows
#check Rainbow.Nested.stack
#print axioms Rainbow.Nested.stack
#check Rainbow.Nested.core
#print axioms Rainbow.Nested.core
#check Rainbow.Nested.safe
#print axioms Rainbow.Nested.safe
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.ChainRate.no_three
#print axioms Rainbow.ChainRate.no_three
#check Rainbow.ChainRate.cheap_end
#print axioms Rainbow.ChainRate.cheap_end
#check Rainbow.ChainRate.peel_ends
#print axioms Rainbow.ChainRate.peel_ends
#check Rainbow.Ascend.accessible
#print axioms Rainbow.Ascend.accessible
#check Rainbow.Ascend.increase
#print axioms Rainbow.Ascend.increase
#check Rainbow.Ascend.crowded
#print axioms Rainbow.Ascend.crowded
#check Rainbow.Ascend.sparseUnion
#print axioms Rainbow.Ascend.sparseUnion
#check Rainbow.Ascend.room
#print axioms Rainbow.Ascend.room
#check Rainbow.Ascend.nearTeam
#print axioms Rainbow.Ascend.nearTeam
#check Rainbow.Layer.prune
#print axioms Rainbow.Layer.prune
#check Rainbow.ChainRate.distribute_two
#print axioms Rainbow.ChainRate.distribute_two
#check Rainbow.radial_bound
#print axioms Rainbow.radial_bound
#check Rainbow.Layer.leaves_le
#print axioms Rainbow.Layer.leaves_le
#check Rainbow.Layer.height_le
#print axioms Rainbow.Layer.height_le
#check Rainbow.Layer.height_attained
#print axioms Rainbow.Layer.height_attained
#check Rainbow.Layer.low_card
#print axioms Rainbow.Layer.low_card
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
#check Rainbow.Cascade.universal
#print axioms Rainbow.Cascade.universal
#check Rainbow.Cascade.upper
#print axioms Rainbow.Cascade.upper
#check Rainbow.Cascade.vanishing
#print axioms Rainbow.Cascade.vanishing
#check Rainbow.Cascade.eight
#print axioms Rainbow.Cascade.eight
#check Rainbow.Cascade.ten
#print axioms Rainbow.Cascade.ten
#check Rainbow.Long.register
#print axioms Rainbow.Long.register
#check Rainbow.Long.Cheap.rest
#print axioms Rainbow.Long.Cheap.rest
#check Rainbow.Long.thin
#print axioms Rainbow.Long.thin
#check Rainbow.Long.Gate.eq
#print axioms Rainbow.Long.Gate.eq
#check Rainbow.Long.fan
#print axioms Rainbow.Long.fan
#check Rainbow.Long.bottleneck
#print axioms Rainbow.Long.bottleneck
#check Rainbow.Long.limited
#print axioms Rainbow.Long.limited
#check Rainbow.Cuts.packets_commute
#print axioms Rainbow.Cuts.packets_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_packets
#print axioms Rainbow.Cuts.grow_packets
#check Rainbow.Cuts.trim_packets
#print axioms Rainbow.Cuts.trim_packets
#check Rainbow.Cuts.reserve_packets
#print axioms Rainbow.Cuts.reserve_packets
#check Rainbow.ChainRate.simultaneous
#print axioms Rainbow.ChainRate.simultaneous
#check Rainbow.ChainRate.restrict_copy
#print axioms Rainbow.ChainRate.restrict_copy
#check Rainbow.ChainRate.least_upper
#print axioms Rainbow.ChainRate.least_upper
#check Rainbow.ChainRate.obstruction
#print axioms Rainbow.ChainRate.obstruction
#check Rainbow.ChainRate.family_order
#print axioms Rainbow.ChainRate.family_order
#check Rainbow.ChainRate.chain_order
#print axioms Rainbow.ChainRate.chain_order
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
#check Rainbow.block_lists
#print axioms Rainbow.block_lists
#check Rainbow.no_roots
#print axioms Rainbow.no_roots
#check Rainbow.supply_mono
#print axioms Rainbow.supply_mono
#check Rainbow.logCard_mono
#print axioms Rainbow.logCard_mono
#check Rainbow.mem_abundant
#print axioms Rainbow.mem_abundant
#check Rainbow.rotate_root
#print axioms Rainbow.rotate_root
#check Rainbow.Layer.Links.band_row
#print axioms Rainbow.Layer.Links.band_row
#check Rainbow.Long.Run.ends
#print axioms Rainbow.Long.Run.ends
#check Rainbow.Long.Run.count
#print axioms Rainbow.Long.Run.count
#check Rainbow.Long.single
#print axioms Rainbow.Long.single
#check Rainbow.Long.Run.join
#print axioms Rainbow.Long.Run.join
#check Rainbow.Long.Run.reverse
#print axioms Rainbow.Long.Run.reverse
#check Rainbow.Long.Clear.reverse
#print axioms Rainbow.Long.Clear.reverse
#check Rainbow.Long.Clear.join
#print axioms Rainbow.Long.Clear.join
#check Rainbow.Long.clearOne
#print axioms Rainbow.Long.clearOne
#check Rainbow.Long.Port.reverse
#print axioms Rainbow.Long.Port.reverse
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
#check Rainbow.Long.scan
#print axioms Rainbow.Long.scan
#check Rainbow.Nested.outside
#print axioms Rainbow.Nested.outside
#check Rainbow.Nested.schedule
#print axioms Rainbow.Nested.schedule
#check Rainbow.Layer.screen
#print axioms Rainbow.Layer.screen
#check Rainbow.ChainRate.certificate
#print axioms Rainbow.ChainRate.certificate
#check Rainbow.ChainRate.seed_placed
#print axioms Rainbow.ChainRate.seed_placed
#check Rainbow.ChainRate.between
#print axioms Rainbow.ChainRate.between
#check Rainbow.ChainRate.chain_between
#print axioms Rainbow.ChainRate.chain_between
#check Rainbow.ChainRate.loose_contains
#print axioms Rainbow.ChainRate.loose_contains
#check Rainbow.ChainRate.longer
#print axioms Rainbow.ChainRate.longer
#check Rainbow.Long.safe6
#print axioms Rainbow.Long.safe6
#check Rainbow.Long.outside6
#print axioms Rainbow.Long.outside6
#check Rainbow.Long.schedule6
#print axioms Rainbow.Long.schedule6
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Long.hierarchy6
#print axioms Rainbow.Long.hierarchy6
#check Rainbow.Long.force6
#print axioms Rainbow.Long.force6
#check Rainbow.mem_fault
#print axioms Rainbow.mem_fault
#check Rainbow.listed_spokes
#print axioms Rainbow.listed_spokes
#check Rainbow.listed_row
#print axioms Rainbow.listed_row
#check Rainbow.Graph.copy_split_one
#print axioms Rainbow.Graph.copy_split_one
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
#check Rainbow.Long.units
#print axioms Rainbow.Long.units
#check Rainbow.Long.add6
#print axioms Rainbow.Long.add6
#check Rainbow.Long.stack6
#print axioms Rainbow.Long.stack6
#check Rainbow.Long.start6
#print axioms Rainbow.Long.start6
#check Rainbow.Cascade.targets
#print axioms Rainbow.Cascade.targets
#check Rainbow.Ascend.limit80
#print axioms Rainbow.Ascend.limit80
#check Rainbow.Ascend.selectTeam
#print axioms Rainbow.Ascend.selectTeam
#check Rainbow.Ascend.different
#print axioms Rainbow.Ascend.different
#check Rainbow.Long.tallCost
#print axioms Rainbow.Long.tallCost
#check Rainbow.Long.paid
#print axioms Rainbow.Long.paid
#check Rainbow.Long.third
#print axioms Rainbow.Long.third
#check Rainbow.Graph.chain_sym
#print axioms Rainbow.Graph.chain_sym
#check Rainbow.Graph.chain_loop
#print axioms Rainbow.Graph.chain_loop
#check Rainbow.Graph.chain_cactus
#print axioms Rainbow.Graph.chain_cactus
#check Rainbow.Graph.chain_free
#print axioms Rainbow.Graph.chain_free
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
#check Rainbow.Long.shade
#print axioms Rainbow.Long.shade
#check Rainbow.Long.leaf
#print axioms Rainbow.Long.leaf
#check Rainbow.Long.firm
#print axioms Rainbow.Long.firm
#check Rainbow.Long.twoSteps
#print axioms Rainbow.Long.twoSteps
#check Rainbow.Nested.tallRich
#print axioms Rainbow.Nested.tallRich
#check Rainbow.Nested.trade
#print axioms Rainbow.Nested.trade
#check Rainbow.Nested.crossing
#print axioms Rainbow.Nested.crossing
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
#check Rainbow.Cascade.Live.charge
#print axioms Rainbow.Cascade.Live.charge
#check Rainbow.Cascade.Live.locked
#print axioms Rainbow.Cascade.Live.locked
#check Rainbow.Cascade.forbidden
#print axioms Rainbow.Cascade.forbidden
#check Rainbow.ChainRate.account
#print axioms Rainbow.ChainRate.account
#check Rainbow.ChainRate.force_fork
#print axioms Rainbow.ChainRate.force_fork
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
#check Rainbow.Nested.fifth_pow
#print axioms Rainbow.Nested.fifth_pow
#check Rainbow.Nested.sixth_eq
#print axioms Rainbow.Nested.sixth_eq
#check Rainbow.Nested.fifth_one
#print axioms Rainbow.Nested.fifth_one
#check Rainbow.Nested.marked
#print axioms Rainbow.Nested.marked
#check Rainbow.Nested.universal
#print axioms Rainbow.Nested.universal
#check Rainbow.Nested.upper
#print axioms Rainbow.Nested.upper
#check Rainbow.Nested.drop
#print axioms Rainbow.Nested.drop
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.ChainRate.width
#print axioms Rainbow.ChainRate.width
#check Rainbow.Cascade.chooseWidths
#print axioms Rainbow.Cascade.chooseWidths
#check Rainbow.Cascade.payLock
#print axioms Rainbow.Cascade.payLock
#check Rainbow.Cascade.allocate
#print axioms Rainbow.Cascade.allocate
#check Rainbow.Blade.five
#print axioms Rainbow.Blade.five
#check Rainbow.Fan.mono
#print axioms Rainbow.Fan.mono
#check Rainbow.butterfly_iff
#print axioms Rainbow.butterfly_iff
#check Rainbow.fan_transversals
#print axioms Rainbow.fan_transversals
#check Rainbow.fan_blocks
#print axioms Rainbow.fan_blocks
#check Rainbow.fan_ring
#print axioms Rainbow.fan_ring
#check Rainbow.Long.SparseSide.cut
#print axioms Rainbow.Long.SparseSide.cut
#check Rainbow.Long.reflected
#print axioms Rainbow.Long.reflected
#check Rainbow.Long.window
#print axioms Rainbow.Long.window
#check Rainbow.Ascend.force7
#print axioms Rainbow.Ascend.force7
#check Rainbow.Ascend.force8
#print axioms Rainbow.Ascend.force8
#print Rainbow.Cascade.payments
#print Rainbow.Cascade.build
#print Rainbow.Cascade.forbidden
#print Rainbow.Cascade.chooseWidths
#print Rainbow.Cascade.allocate
#print Rainbow.Cascade.universal
#print Rainbow.Cascade.upper
#print Rainbow.Cascade.vanishing
#print Rainbow.Cascade.eight
#print Rainbow.Cascade.ten
#print Rainbow.Cascade.targets
#print Rainbow.Ascend.walls
#print Rainbow.Ascend.anchor
#print Rainbow.Ascend.incompatible
#print Rainbow.Ascend.different
#print Rainbow.Ascend.clash7
#print Rainbow.Ascend.clash8
#print Rainbow.Ascend.force7
#print Rainbow.Ascend.force8
#print Rainbow.Ascend.vector7
#print Rainbow.Ascend.vector8
#print Rainbow.Ascend.seven_order
#print Rainbow.Ascend.eight_order
#print Rainbow.Ascend.drops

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
