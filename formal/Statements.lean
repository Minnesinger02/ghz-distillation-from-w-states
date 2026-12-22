import S7
open S7

-- Theorem 1
#check S7.symmetric_results
#check S7.reliable_protocol
#check S7.reliable_rate_interval
#check S7.finite_length_protocol
#check S7.zero_reliable
#check S7.entropy_share
#check S7.tripartite_results

-- Theorem 2
#check S7.sw_minimum
#check S7.one_sender_swOpt_eq
#check S7.physStage_potential_step
#check S7.history_scope_theorem
#check S7.history_pool
#check S7.weighted_stage
#check S7.pool_bound
#check S7.weighted_scope_theorem

-- Lemma 3
#check S7.alphabet_card
#check S7.joint_protocol_integer
#check S7.joint_protocol_one
#check S7.joint_protocol_liminf

-- Corollary 4
#check S7.unequal_operational
#check S7.exact_domination
#check S7.separate_exact

-- Lemma 5
#check S7.balanced_refinement_strict
#check S7.sweep_bounds_bits
#check S7.grid_infimum
#check S7.balanced_identity

-- Theorem 6
#check S7.uniform_length_protocol
#check S7.growing_length_protocol

-- Lemma 7
#check S7.sourceU_formula
#check S7.distinguished_convex
#check S7.distinguished_anti

-- Lemma 8
#check S7.local_measurement
#check S7.physPost_representable

-- Corollary 9
#check S7.history_orbit_optimal_bits
#check S7.weighted_orbit_theorem
#check S7.orbit_operational
#check S7.orbit_results

-- Proposition 10
#check S7.finite_product_overlap
#check S7.product_event_bound
#check S7.finite_output_product
#check S7.adaptive_overlap
#check S7.choi_ae_psd
#check S7.choi_columns_exist
#check S7.choi_local_refinement
#check S7.cp_event_map
#check S7.cp_refinement
#check S7.cp_entangled_event
#check S7.cp_history_adaptive
#check S7.cp_history_overlap
#check S7.cp_model_interval
#check S7.model_interval
#check S7.tripartite_interval

-- Examples
#check S7.bell_pooling_superadditive
#check S7.collective_outside_scope
#check S7.collective_probability
#check S7.one_sweep_value
#check S7.two_sweep_value
#check S7.two_sweep_margin
#check S7.table_values
#check S7.receiver_values
#check S7.two_sweep_positions
#check S7.short_protocol
#check S7.eighteen_broadcasts
#check S7.three_rate_bracket
#check S7.ceiling_bracket
#print S7.Valid
#print S7.initial
#print S7.rate
#print S7.GHZProtocol
#print S7.LOCCRate
#print S7.Distillable
#print S7.ListDistillable
#print S7.Executes
#print S7.TraceWithin
#print S7.JointProtocol
#print S7.SWFeasible
#print S7.PoolRun
#print S7.poolSymRates
#print S7.poolOrbitRates
#print S7.ProductOutput
#print S7.OuterOutput
#print S7.modelRates
#print S7.CPMeasure
#print S7.cpExtension
#print S7.CPHistory
#print S7.cpOutput
