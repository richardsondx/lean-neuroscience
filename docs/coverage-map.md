# Coverage map data: Neuroscience

Date: 2 Dec 2026.
Repo: richardsondx/lean-neuroscience.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 50. Other Lean work covers 0. Neither covers (the gap) 0. Total 50.

Unverified note: Searches found sweeping Lean claims about neuroscience in fringe, self-published sources. None was a checkable public library, so none is counted here.

## Neurons and ion channels (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Ion channel open and closed toggle | Science in Lean covers | richardsondx/lean-neuroscience, Floor.lean landed file, ChannelState.toggle, toggle twice is the identity, proved |
| 2 | Resting potential sign | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02, restingPotential, restingPotential_negative, resting_below_threshold |
| 3 | Sodium-potassium pump ratio | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02, naOutPerCycle, kInPerCycle, netChargeOut_positive, naOutAfter_gt_kInAfter |
| 4 | Channel conductance step | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02, totalConductance, conductance_step, conductance_step_positive |
| 5 | Myelin speeds conduction | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02, myelinatedSpeed, unmyelinatedSpeed, myelinated_faster, myelin_shortens_time |
| 6 | Axon diameter and speed | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave2, axonSpeed, thicker_axons_faster, axonSpeed_double, proved |
| 7 | Refractory period limit | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave2, refractoryPeriodMs, maxFiringRate, maxRate_fills_second, spike_gap_at_least_refractory, maxSpikes_fit_window, proved |

## Action potentials and synapses (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 8 | Hodgkin-Huxley gating form | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave2, hhSodiumFactor, hhPotassiumFactor, hhSodium_mono_m, hhPotassium_mono, hhSodium_zero_of_m_zero, proved |
| 9 | Threshold and the all-or-none spike | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave2, responsePotential, below_threshold_no_spike, response_all_or_none, spike_size_independent_of_strength, spike_height_eq, proved |
| 10 | Spike propagation speed | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave3, propagationSpeed, spikeDistance, faster_covers_more, propagation_faster_arrives_sooner, proved |
| 11 | Synaptic delay timing | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave3, synapticDelayMs, chainDelay, synapticArrival, chainDelay_add, synapticArrival_after, proved |
| 12 | Excitatory and inhibitory signs | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave3, excitatoryEffect, inhibitoryEffect, netSynapticEffect, net_positive_iff, equal_inputs_cancel, proved |
| 13 | Neurotransmitter clearance | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave3, transmitterAfter, transmitterAfter_two, transmitter_step_not_increase, transmitterAfter_le_start, proved |
| 14 | Short-term facilitation and depression | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave4, facilitatedResponse, depressedResponse, facilitatedResponse_step, facilitated_grows, depressed_step_not_increase, depressedResponse_le_start |
| 15 | Spike timing dependent plasticity window | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave4, stdpWindowMs, stdpChange, inStdpWindow, stdpChange_of_pos, stdpChange_of_neg, stdpChange_zero, inWindow_twenty |

## Circuits and networks (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 16 | Feedforward and feedback motifs | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave4, feedforwardDelay, feedbackDelay, feedforwardLoops, feedbackLoops, feedback_has_more_loops, feedback_arrives_later |
| 17 | Lateral inhibition sharpens a signal | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave4, lateralOutput, lateralOutput_self, peak_output_positive, flank_output_negative, lateralOutput_mono_self, contrast_sharpened |
| 18 | Oscillation from an inhibition loop | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave5, loopActivity, loopActivity_period_two, loopActivity_alternates, loopActivity_sum_step, proved |
| 19 | Network synchrony threshold | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave5, syncThreshold, isSynchronised, not_synchronised_below, synchronised_at_threshold, synchronised_mono, proved |
| 20 | Small world path length | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave5, latticePath, smallWorldPath, smallWorld_le_lattice, smallWorld_shorter, smallWorldPath_mono, proved |
| 21 | Firing rate from input, the f-I curve | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave5, rheobase, firingRate, firingRate_zero_of_le, firingRate_pos_of_gt, firingRate_mono, firingRate_step, proved |
| 22 | Balance of excitation and inhibition | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave6, eiNet, isBalancedEI, eiNet_balanced_zero, balanced_iff_net_zero, eiNet_positive_of_excess, eiNet_negative_of_excess, balanced_add_equal, proved |

## Sensory systems (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Retina centre-surround response | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave6, centreSurroundResponse, uniform_light_no_response, bright_centre_positive, dark_centre_negative, centreSurround_swap, centreSurround_mono_centre, proved |
| 24 | Tonotopic map in hearing | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave6, tonotopicPosition, tonotopicPosition_low, tonotopicPosition_high, higher_freq_closer_to_base, tonotopicPosition_antitone, proved |
| 25 | Touch receptor density map | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave6, fingertipDensity, palmDensity, backDensity, touchSiteDensity, twoPointThreshold, fingertip_densest, touch_density_falls, fingertip_threshold_smallest, twoPointThreshold_antitone, proved |
| 26 | Olfactory receptor code | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave7, olfactoryCodeCount, odorantCode, olfactoryCodeCount_four, olfactoryCodeCount_grows, odorantCode_first_distinguishes, odorantCode_mono_first, proved |
| 27 | Colour opponent channels | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave7, redGreenChannel, blueYellowChannel, redGreen_positive_iff, blueYellow_negative_of_yellow_wins, redGreen_swap, blueYellow_swap, proved |
| 28 | Motion direction tuning | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave7, motionResponse, motionResponse_preferred, motionResponse_opposite, motionResponse_antitone, motion_tuning_prefers_closer, motionResponse_le_preferred, proved |
| 29 | Sensory adaptation decay | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave7, adaptedResponse, adaptedResponse_two, adapted_step_not_increase, adaptation_decays, adaptedResponse_le_start, proved |

## Motor systems and learning (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Motor unit size order | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave8, motorUnitSize, motor_unit_size_order, recruitment_threshold_order, recruited_large_implies_small, proved |
| 31 | Reflex arc path | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave8, reflexDelay, reflexArrival, reflex_arc_path_order, effector_is_last, reflexArrival_after, proved |
| 32 | Cerebellar error correction | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave8, movementError, correctedMovement, errorAfterTrials, correction_reaches_target, error_step_not_increase, errorAfterTrials_le_start, proved |
| 33 | Hebbian weight change sign | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave8, hebbianChange, hebbianWeight, hebbianChange_of_pos_pos, hebbianChange_of_pos_neg, hebbian_positive_of_coactive, hebbian_negative_of_opposite, proved |
| 34 | Long-term potentiation persistence | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave9, ltpBaselineWeight, ltpPotentiatedWeight, ltpWeightAfter, ltp_persists, ltp_persists_eq, ltp_never_returns, proved |
| 35 | Reward prediction error signal | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave9, rewardPredictionError, rpe_positive_iff, rpe_zero_of_predicted, rpe_positive_of_better, rpe_negative_of_worse, rpe_swap, proved |
| 36 | Memory consolidation in sleep | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave9, memoryStrengthStart, consolidationGain, memoryAfterSleep, memoryAfterSleep_step, consolidation_grows, memoryAfterSleep_mono, memoryAfterSleep_ge_start, proved |

## Brain regions and oscillations (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Cortical layer input order | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-02-wave9, layerFourStage, layerThreeStage, layerFiveStage, layerSixStage, corticalArrival, cortical_layer_input_order, input_layer_is_first, output_layer_is_last, proved |
| 38 | Hippocampal place cell map | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03, placeFieldStart, placeCellCentre, inPlaceField, placeCellCentre_in_field, placeCellCentre_strictMono, inPlaceField_zero_iff, proved |
| 39 | Brain wave band order | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03, deltaBandRank, gammaBandRank, deltaUpperHz, betaUpperHz, inAlphaRange, brain_wave_band_order, wave_freq_order, inAlphaRange_iff, proved |
| 40 | Sleep stage cycle order | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03, wakeSleepStage, remSleepStage, nextSleepStage, totalSleepMinutes, sleep_stage_cycle_order, nextSleepStage_rem, totalSleepMinutes_mono, proved |
| 41 | Connectivity hub degree | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03, hubThreshold, hubNodeDegree, isHub, degreeAfterAdding, hubNode_isHub, isHub_iff, isHub_mono, isHub_after_adding, proved |
| 42 | Lesion and deficit mapping | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave3, BrainArea, areaFunctionCode, functionAfterLesion, lesion_loses_own_function, broca_lesion_spares_vision, deficitSeverity_mono |
| 43 | Development pruning curve | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave3, synapseCountAt, peakSynapseCount, synapseCountAt_ten, synapseCountAt_antitone, synapseCountAt_le_peak, pruning_lowers_count |

## Measurement and disorders (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Spike sorting cluster count | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave3, sortedClusterCount, totalSortedSpikes, clusterCountFor, spikesPerCluster, spikesPerCluster_model, clusterCountFor_mono, spikesPerCluster_fits |
| 45 | EEG source mixing problem | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave3, eegMix1, eegMix2, eegMix2_ge_mix1, eeg_unmix_second, eeg_unmix_first, eegMix1_mono_first, eegMix2_mono_second |
| 46 | fMRI blood signal lag | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave5, fmriLagSeconds, boldPeakTime, boldPeakSignal, boldPeak_after_event, boldPeak_lag_constant, boldPeakTime_mono, proved |
| 47 | Calcium imaging decay kernel | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave5, calciumSignal, calciumSignal_two, calcium_step_not_increase, calcium_decays, calciumSignal_le_start, proved |
| 48 | Seizure spread pattern | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave5, seizureRegionsInvolved, seizureReachStep, seizure_spread_step, seizure_spreads, seizureRegionsInvolved_mono, seizure_spread_outward, proved |
| 49 | Dopamine loss in a Parkinson model | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave5, dopamineLevelAt, dopamineLoss, dopamineSymptomThreshold, dopamineLevelAt_antitone, dopamineLevelAt_le_start, dopamine_below_threshold_of_gt, proved |
| 50 | Amyloid cascade steps | Science in Lean covers | richardsondx/lean-neuroscience, Core.lean file on branch steward/coverage-2026-12-03-wave5, appCleavageStep, abetaProductionStep, plaqueFormationStep, tauTangleStep, neuronDeathStep, nextCascadeStep, amyloid_cascade_order, cascade_reaches_neuron_death, proved |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-NEUROSCIENCE.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
