import Init

/-!
# Neuroscience, core

Textbook rules for the first gap problems, in Lean core only.
Every proof in this file is complete.

22. Balance of excitation and inhibition
23. Retina centre-surround response
24. Tonotopic map in hearing
25. Touch receptor density map
26. Olfactory receptor code
27. Colour opponent channels
28. Motion direction tuning
29. Sensory adaptation decay
30. Motor unit size order
31. Reflex arc path
32. Cerebellar error correction
33. Hebbian weight change sign
34. Long-term potentiation persistence
35. Reward prediction error signal
36. Memory consolidation in sleep
37. Cortical layer input order
38. Lesion and deficit mapping
39. Development pruning curve
40. Spike sorting cluster count
41. EEG source mixing problem
-/

namespace Neuroscience.Core

/-! ## Problem 2: Resting potential sign

The resting membrane potential is about -70 mV.
The inside of the cell is negative relative to the outside.
-/

/-- Resting membrane potential, in millivolts. -/
def restingPotential : Int := -70

/-- Action potential threshold, in millivolts. -/
def thresholdPotential : Int := -55

/-- Peak of a typical action potential, in millivolts. -/
def peakPotential : Int := 30

theorem restingPotential_eq : restingPotential = -70 := rfl

theorem restingPotential_negative : restingPotential < 0 := by
  unfold restingPotential; omega

theorem resting_below_threshold : restingPotential < thresholdPotential := by
  unfold restingPotential thresholdPotential; omega

theorem resting_below_peak : restingPotential < peakPotential := by
  unfold restingPotential peakPotential; omega

theorem threshold_below_peak : thresholdPotential < peakPotential := by
  unfold thresholdPotential peakPotential; omega

/-- The sign rule: at rest the inside is negative, so the potential is below zero. -/
theorem resting_sign_negative (v : Int) (h : v = restingPotential) : v < 0 := by
  rw [h]; exact restingPotential_negative

/-! ## Problem 3: Sodium-potassium pump ratio

Per cycle, using one ATP, the pump moves 3 sodium ions out
and 2 potassium ions in. The ratio is 3 to 2.
Net charge moved out is +1, so the pump is electrogenic.
-/

/-- Sodium ions pumped out per cycle. -/
def naOutPerCycle : Nat := 3

/-- Potassium ions pumped in per cycle. -/
def kInPerCycle : Nat := 2

/-- Total ions moved per cycle. -/
def ionsPerCycle : Nat := naOutPerCycle + kInPerCycle

/-- Net charge moved out per cycle, in elementary charges. -/
def netChargeOutPerCycle : Int := (naOutPerCycle : Int) - (kInPerCycle : Int)

theorem naOut_eq : naOutPerCycle = 3 := rfl

theorem kIn_eq : kInPerCycle = 2 := rfl

theorem ionsPerCycle_eq : ionsPerCycle = 5 := rfl

theorem pump_more_na_than_k : kInPerCycle < naOutPerCycle := by
  unfold naOutPerCycle kInPerCycle; omega

theorem netChargeOut_eq : netChargeOutPerCycle = 1 := rfl

theorem netChargeOut_positive : 0 < netChargeOutPerCycle := by
  unfold netChargeOutPerCycle naOutPerCycle kInPerCycle; omega

/-- After `n` cycles, sodium out is `3 * n` and potassium in is `2 * n`. -/
def naOutAfter (n : Nat) : Nat := naOutPerCycle * n

def kInAfter (n : Nat) : Nat := kInPerCycle * n

theorem naOutAfter_eq (n : Nat) : naOutAfter n = 3 * n := rfl

theorem kInAfter_eq (n : Nat) : kInAfter n = 2 * n := rfl

theorem naOutAfter_ten : naOutAfter 10 = 30 := rfl

theorem kInAfter_ten : kInAfter 10 = 20 := rfl

theorem naOutAfter_gt_kInAfter (n : Nat) (h : 0 < n) :
    kInAfter n < naOutAfter n := by
  unfold naOutAfter kInAfter naOutPerCycle kInPerCycle; omega

/-! ## Problem 4: Channel conductance step

Each open channel adds the same unit conductance.
With `n` open channels of unit conductance `g`, total
conductance is `n * g`. Opening one more channel steps
the total up by exactly `g`.
-/

/-- Total conductance from `n` open channels of unit conductance `g`. -/
def totalConductance (g n : Nat) : Nat := g * n

theorem totalConductance_zero (g : Nat) : totalConductance g 0 = 0 := rfl

theorem totalConductance_one (g : Nat) : totalConductance g 1 = g := by
  unfold totalConductance; exact Nat.mul_one g

theorem conductance_step (g n : Nat) :
    totalConductance g (n + 1) = totalConductance g n + g := by
  unfold totalConductance; rw [Nat.mul_add, Nat.mul_one]

theorem conductance_step_positive (g n : Nat) (hg : 0 < g) :
    totalConductance g n < totalConductance g (n + 1) := by
  rw [conductance_step]; omega

theorem totalConductance_three (g : Nat) : totalConductance g 3 = 3 * g := by
  unfold totalConductance; omega

theorem conductance_monotone (g n : Nat) :
    totalConductance g n ≤ totalConductance g (n + 1) := by
  rw [conductance_step]; omega

/-! ## Problem 5: Myelin speeds conduction

A myelinated axon conducts much faster than an unmyelinated
axon of the same length. In this textbook model the
unmyelinated speed is 1 m/s and the myelinated speed is
50 m/s, so myelin gives a 50-fold speed and a shorter
travel time over the same distance.
-/

/-- Conduction speed without myelin, in metres per second. -/
def unmyelinatedSpeed : Nat := 1

/-- Conduction speed with myelin, in metres per second. -/
def myelinatedSpeed : Nat := 50

theorem myelinated_faster : unmyelinatedSpeed < myelinatedSpeed := by
  unfold unmyelinatedSpeed myelinatedSpeed; omega

theorem myelinated_speed_ratio : myelinatedSpeed = 50 * unmyelinatedSpeed := rfl

/-- Travel time over a distance at a fixed speed model:
    time steps are distance divided by speed, stated here by
    the exact products for a 50 metre axon. -/
theorem travel_50m_unmyelinated : 50 * unmyelinatedSpeed = 50 := rfl

theorem travel_50m_myelinated : 1 * myelinatedSpeed = 50 := rfl

/-- Over 50 metres, the myelinated axon needs 1 time unit
    where the unmyelinated axon needs 50, for the same distance. -/
theorem myelin_shortens_time : 1 < 50 ∧ 1 * myelinatedSpeed = 50 * unmyelinatedSpeed := by
  constructor
  · omega
  · rfl

/-! ## Problem 6: Axon diameter and speed

For a myelinated axon, conduction speed grows in proportion
to the fibre diameter: a thicker axon conducts faster.
In this textbook model the speed, in metres per second, is
6 times the diameter in micrometres, so doubling the
diameter doubles the speed.
-/

/-- Conduction speed of a myelinated axon of the given
    diameter (micrometres), in metres per second. -/
def axonSpeed (diameter : Nat) : Nat := 6 * diameter

theorem axonSpeed_eq (d : Nat) : axonSpeed d = 6 * d := rfl

theorem axonSpeed_one : axonSpeed 1 = 6 := rfl

theorem axonSpeed_ten : axonSpeed 10 = 60 := rfl

theorem axonSpeed_zero : axonSpeed 0 = 0 := rfl

/-- A strictly thicker axon conducts strictly faster. -/
theorem thicker_axons_faster (d₁ d₂ : Nat) (h : d₁ < d₂) :
    axonSpeed d₁ < axonSpeed d₂ := by
  unfold axonSpeed; omega

/-- Speed is monotone in diameter. -/
theorem axonSpeed_mono (d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    axonSpeed d₁ ≤ axonSpeed d₂ := by
  unfold axonSpeed; omega

/-- Doubling the diameter doubles the speed. -/
theorem axonSpeed_double (d : Nat) : axonSpeed (2 * d) = 2 * axonSpeed d := by
  unfold axonSpeed; omega

/-- A positive diameter gives a positive speed. -/
theorem axonSpeed_pos (d : Nat) (h : 0 < d) : 0 < axonSpeed d := by
  unfold axonSpeed; omega

/-! ## Problem 7: Refractory period limit

After a spike, the axon cannot spike again during the
absolute refractory period. In this textbook model that
period is 2 milliseconds, so spikes are at least 2 ms
apart and the firing rate is capped at 500 spikes per
second: 500 spikes, each needing 2 ms, fill 1000 ms.
-/

/-- Absolute refractory period, in milliseconds. -/
def refractoryPeriodMs : Nat := 2

/-- Largest firing rate the refractory period allows,
    in spikes per second. -/
def maxFiringRate : Nat := 500

theorem refractoryPeriod_pos : 0 < refractoryPeriodMs := by
  unfold refractoryPeriodMs; omega

theorem maxRate_fills_second : maxFiringRate * refractoryPeriodMs = 1000 := rfl

/-- Earliest time of the next spike after a spike at `t`. -/
def nextSpikeTime (t : Nat) : Nat := t + refractoryPeriodMs

theorem nextSpikeTime_eq (t : Nat) : nextSpikeTime t = t + 2 := rfl

/-- Two spikes are separated by at least the refractory period. -/
theorem spike_gap_at_least_refractory (t : Nat) :
    refractoryPeriodMs ≤ nextSpikeTime t - t := by
  unfold nextSpikeTime refractoryPeriodMs; omega

theorem nextSpike_strictly_after (t : Nat) : t < nextSpikeTime t := by
  unfold nextSpikeTime refractoryPeriodMs; omega

/-- Most spikes that fit in a window of `d` milliseconds:
    one per refractory period. -/
def maxSpikesInWindow (d : Nat) : Nat := d / refractoryPeriodMs

theorem maxSpikesInWindow_second : maxSpikesInWindow 1000 = 500 := rfl

theorem maxSpikesInWindow_ten : maxSpikesInWindow 10 = 5 := rfl

/-- The spikes counted for a window really fit in it:
    their total refractory time does not exceed the window. -/
theorem maxSpikes_fit_window (d : Nat) :
    maxSpikesInWindow d * refractoryPeriodMs ≤ d := by
  unfold maxSpikesInWindow refractoryPeriodMs; omega

/-- A longer window never allows fewer spikes. -/
theorem maxSpikes_mono (d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    maxSpikesInWindow d₁ ≤ maxSpikesInWindow d₂ := by
  unfold maxSpikesInWindow refractoryPeriodMs
  exact Nat.div_le_div_right h

/-! ## Problem 8: Hodgkin-Huxley gating form

In the Hodgkin-Huxley model the sodium conductance carries
the gating factor `m^3 * h`: three activation gates `m` and
one inactivation gate `h` must all be open. The potassium
conductance carries the factor `n^4`: four activation gates.
Gate levels here are whole numbers, so the factors are the
exact powers in the model.
-/

/-- Sodium gating factor `m^3 * h`. -/
def hhSodiumFactor (m h : Nat) : Nat := m ^ 3 * h

/-- Potassium gating factor `n^4`. -/
def hhPotassiumFactor (n : Nat) : Nat := n ^ 4

theorem hhSodium_all_open : hhSodiumFactor 1 1 = 1 := rfl

theorem hhPotassium_one : hhPotassiumFactor 1 = 1 := rfl

theorem hhPotassium_two : hhPotassiumFactor 2 = 16 := rfl

theorem hhSodium_m_two_h_one : hhSodiumFactor 2 1 = 8 := rfl

/-- If the activation gate is shut, there is no sodium factor,
    however open the inactivation gate is. -/
theorem hhSodium_zero_of_m_zero (h : Nat) : hhSodiumFactor 0 h = 0 := by
  simp [hhSodiumFactor]

/-- If the inactivation gate is shut, there is no sodium factor. -/
theorem hhSodium_zero_of_h_zero (m : Nat) : hhSodiumFactor m 0 = 0 := by
  unfold hhSodiumFactor; exact Nat.mul_zero _

/-- If the potassium gate is shut, there is no potassium factor. -/
theorem hhPotassium_zero : hhPotassiumFactor 0 = 0 := rfl

/-- The sodium factor is monotone in the activation gate. -/
theorem hhSodium_mono_m (m₁ m₂ h : Nat) (hm : m₁ ≤ m₂) :
    hhSodiumFactor m₁ h ≤ hhSodiumFactor m₂ h := by
  unfold hhSodiumFactor
  exact Nat.mul_le_mul_right h (Nat.pow_le_pow_left hm 3)

/-- The sodium factor is monotone in the inactivation gate. -/
theorem hhSodium_mono_h (m h₁ h₂ : Nat) (hh : h₁ ≤ h₂) :
    hhSodiumFactor m h₁ ≤ hhSodiumFactor m h₂ := by
  unfold hhSodiumFactor
  exact Nat.mul_le_mul_left _ hh

/-- The potassium factor is monotone in its gate. -/
theorem hhPotassium_mono (n₁ n₂ : Nat) (hn : n₁ ≤ n₂) :
    hhPotassiumFactor n₁ ≤ hhPotassiumFactor n₂ := by
  unfold hhPotassiumFactor
  exact Nat.pow_le_pow_left hn 4

/-- A positive gate level gives a positive potassium factor. -/
theorem hhPotassium_pos (n : Nat) (h : 0 < n) : 0 < hhPotassiumFactor n := by
  unfold hhPotassiumFactor; exact Nat.pow_pos h

/-! ## Problem 9: Threshold and the all-or-none spike

A stimulus below threshold gives no spike: the membrane
stays at the resting potential. A stimulus at or above
threshold gives a full spike to the peak potential, of the
same size every time. The spike is all or none: its height
does not grow with a stronger stimulus.
-/

/-- Membrane response to a stimulus potential: the peak if
    the stimulus reaches threshold, the resting potential
    otherwise. -/
def responsePotential (stimulus : Int) : Int :=
  if thresholdPotential ≤ stimulus then peakPotential else restingPotential

/-- A stimulus below threshold produces no spike. -/
theorem below_threshold_no_spike (s : Int) (h : s < thresholdPotential) :
    responsePotential s = restingPotential := by
  unfold responsePotential
  rw [ite_eq_right (by omega : ¬ thresholdPotential ≤ s)]

/-- A stimulus at threshold produces a full spike. -/
theorem at_threshold_spikes : responsePotential thresholdPotential = peakPotential := by
  unfold responsePotential
  rw [ite_eq_left (by omega : thresholdPotential ≤ thresholdPotential)]

/-- A stimulus above threshold produces the same full spike. -/
theorem above_threshold_full_spike (s : Int) (h : thresholdPotential ≤ s) :
    responsePotential s = peakPotential := by
  unfold responsePotential
  rw [ite_eq_left h]

/-- All or none: every response is either rest or the full peak,
    never anything in between. -/
theorem response_all_or_none (s : Int) :
    responsePotential s = restingPotential ∨ responsePotential s = peakPotential := by
  unfold responsePotential
  by_cases h : thresholdPotential ≤ s
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

/-- Two suprathreshold stimuli of different strengths give
    spikes of exactly the same height. -/
theorem spike_size_independent_of_strength (s₁ s₂ : Int)
    (h₁ : thresholdPotential ≤ s₁) (h₂ : thresholdPotential ≤ s₂) :
    responsePotential s₁ = responsePotential s₂ := by
  rw [above_threshold_full_spike s₁ h₁, above_threshold_full_spike s₂ h₂]

/-- The full spike height, peak minus resting, is 100 mV. -/
theorem spike_height_eq : peakPotential - restingPotential = 100 := rfl

/-! ## Problem 10: Spike propagation speed

A spike travels along the axon at a fixed conduction speed.
Distance covered is speed times time, so a faster axon
covers more distance in the same time, and the arrival
time over a fixed distance is shorter at a higher speed.
In this textbook model the propagation speed is 25 m/s.
-/

/-- Spike propagation speed, in metres per second. -/
def propagationSpeed : Nat := 25

/-- Distance a spike covers at speed `v` in time `t`. -/
def spikeDistance (v t : Nat) : Nat := v * t

theorem propagationSpeed_eq : propagationSpeed = 25 := rfl

theorem spikeDistance_eq (v t : Nat) : spikeDistance v t = v * t := rfl

theorem spikeDistance_at_speed (t : Nat) :
    spikeDistance propagationSpeed t = 25 * t := rfl

theorem spikeDistance_four : spikeDistance propagationSpeed 4 = 100 := rfl

theorem spikeDistance_zero_time (v : Nat) : spikeDistance v 0 = 0 := by
  unfold spikeDistance; exact Nat.mul_zero v

/-- A faster speed covers strictly more distance in a positive time. -/
theorem faster_covers_more (v₁ v₂ t : Nat) (hv : v₁ < v₂) (ht : 0 < t) :
    spikeDistance v₁ t < spikeDistance v₂ t := by
  unfold spikeDistance; exact Nat.mul_lt_mul_of_pos_right hv ht

/-- Distance is monotone in time at a fixed speed. -/
theorem spikeDistance_mono_time (v t₁ t₂ : Nat) (h : t₁ ≤ t₂) :
    spikeDistance v t₁ ≤ spikeDistance v t₂ := by
  unfold spikeDistance; exact Nat.mul_le_mul_left v h

/-- Doubling the travel time doubles the distance. -/
theorem spikeDistance_double_time (v t : Nat) :
    spikeDistance v (2 * t) = 2 * spikeDistance v t := by
  unfold spikeDistance
  rw [show v * (2 * t) = (v * 2) * t from (Nat.mul_assoc v 2 t).symm,
    show v * 2 = 2 * v from Nat.mul_comm v 2, Nat.mul_assoc]

/-- Over 100 metres, the spike at 25 m/s needs 4 time units
    where a spike at 10 m/s needs 10, for the same distance. -/
theorem propagation_faster_arrives_sooner :
    4 < 10 ∧ spikeDistance propagationSpeed 4 = spikeDistance 10 10 := by
  constructor
  · omega
  · rfl

/-! ## Problem 11: Synaptic delay timing

A chemical synapse adds a fixed delay between the arrival
of a spike at the terminal and the response in the next
cell. In this textbook model the delay is 1 millisecond
per synapse, so a chain of `n` synapses adds `n` ms and
delays add along the chain.
-/

/-- Synaptic delay per synapse, in milliseconds. -/
def synapticDelayMs : Nat := 1

/-- Total delay across a chain of `n` synapses. -/
def chainDelay (n : Nat) : Nat := n * synapticDelayMs

/-- Arrival time in the target cell for a spike leaving at `t`
    across `n` synapses. -/
def synapticArrival (t n : Nat) : Nat := t + chainDelay n

theorem synapticDelay_pos : 0 < synapticDelayMs := by
  unfold synapticDelayMs; omega

theorem chainDelay_eq (n : Nat) : chainDelay n = n := by
  unfold chainDelay synapticDelayMs; omega

theorem chainDelay_zero : chainDelay 0 = 0 := rfl

theorem chainDelay_three : chainDelay 3 = 3 := rfl

theorem synapticArrival_eq (t n : Nat) : synapticArrival t n = t + n := by
  unfold synapticArrival; rw [chainDelay_eq]

/-- The response is strictly after the spike when the chain
    has at least one synapse. -/
theorem synapticArrival_after (t n : Nat) (h : 0 < n) :
    t < synapticArrival t n := by
  rw [synapticArrival_eq]; omega

/-- Delays add: a chain split in two parts has the sum of
    the two parts' delays. -/
theorem chainDelay_add (a b : Nat) :
    chainDelay (a + b) = chainDelay a + chainDelay b := by
  rw [chainDelay_eq, chainDelay_eq, chainDelay_eq]

/-- A longer chain never arrives earlier. -/
theorem synapticArrival_mono (t n₁ n₂ : Nat) (h : n₁ ≤ n₂) :
    synapticArrival t n₁ ≤ synapticArrival t n₂ := by
  rw [synapticArrival_eq, synapticArrival_eq]; omega

/-! ## Problem 12: Excitatory and inhibitory signs

An excitatory synapse pushes the membrane potential up,
an inhibitory synapse pushes it down. In this textbook
model each excitatory input adds +1 unit and each
inhibitory input adds -1 unit, so the net effect is the
excitatory count minus the inhibitory count, positive
when excitation wins and negative when inhibition wins.
-/

/-- Effect of one excitatory input, in units. -/
def excitatoryEffect : Int := 1

/-- Effect of one inhibitory input, in units. -/
def inhibitoryEffect : Int := -1

/-- Net effect of `e` excitatory and `i` inhibitory inputs. -/
def netSynapticEffect (e i : Nat) : Int :=
  (e : Int) * excitatoryEffect + (i : Int) * inhibitoryEffect

theorem excitatory_positive : 0 < excitatoryEffect := by
  unfold excitatoryEffect; omega

theorem inhibitory_negative : inhibitoryEffect < 0 := by
  unfold inhibitoryEffect; omega

theorem netSynapticEffect_eq (e i : Nat) :
    netSynapticEffect e i = (e : Int) - (i : Int) := by
  unfold netSynapticEffect excitatoryEffect inhibitoryEffect; omega

/-- Excitation alone gives a positive net effect. -/
theorem excitation_alone_positive (e : Nat) (h : 0 < e) :
    0 < netSynapticEffect e 0 := by
  rw [netSynapticEffect_eq]; omega

/-- Inhibition alone gives a negative net effect. -/
theorem inhibition_alone_negative (i : Nat) (h : 0 < i) :
    netSynapticEffect 0 i < 0 := by
  rw [netSynapticEffect_eq]; omega

/-- Equal excitatory and inhibitory counts cancel exactly. -/
theorem equal_inputs_cancel (n : Nat) : netSynapticEffect n n = 0 := by
  rw [netSynapticEffect_eq]; omega

/-- The net effect is positive exactly when excitation wins. -/
theorem net_positive_iff (e i : Nat) :
    0 < netSynapticEffect e i ↔ i < e := by
  rw [netSynapticEffect_eq]; constructor <;> intro h <;> omega

/-- Adding one excitatory input raises the net effect by 1. -/
theorem add_excitatory_raises (e i : Nat) :
    netSynapticEffect (e + 1) i = netSynapticEffect e i + 1 := by
  rw [netSynapticEffect_eq, netSynapticEffect_eq]; omega

/-- Adding one inhibitory input lowers the net effect by 1. -/
theorem add_inhibitory_lowers (e i : Nat) :
    netSynapticEffect e (i + 1) = netSynapticEffect e i - 1 := by
  rw [netSynapticEffect_eq, netSynapticEffect_eq]; omega

/-! ## Problem 13: Neurotransmitter clearance

After release, transmitter in the cleft is cleared, so the
amount left falls over time and never rises. In this
textbook model the amount starts at 80 units and halves
at each clearance step, giving 40, 20, 10, and so on.
-/

/-- Transmitter amount left after `n` clearance steps,
    starting from 80 units and halving each step. -/
def transmitterAfter : Nat → Nat
  | 0 => 80
  | n + 1 => transmitterAfter n / 2

theorem transmitterAfter_zero : transmitterAfter 0 = 80 := rfl

theorem transmitterAfter_one : transmitterAfter 1 = 40 := rfl

theorem transmitterAfter_two : transmitterAfter 2 = 20 := rfl

theorem transmitterAfter_three : transmitterAfter 3 = 10 := rfl

theorem transmitterAfter_four : transmitterAfter 4 = 5 := rfl

/-- Each clearance step never raises the amount left. -/
theorem transmitter_step_not_increase (n : Nat) :
    transmitterAfter (n + 1) ≤ transmitterAfter n := by
  show transmitterAfter n / 2 ≤ transmitterAfter n
  exact Nat.div_le_self _ _

/-- Clearance strictly lowers a positive even amount:
    after one step from the start, 40 is below 80. -/
theorem transmitter_clears : transmitterAfter 1 < transmitterAfter 0 := by
  decide

/-- The amount left never exceeds the starting amount. -/
theorem transmitterAfter_le_start (n : Nat) : transmitterAfter n ≤ 80 := by
  induction n with
  | zero => exact Nat.le_refl 80
  | succ k ih =>
    calc transmitterAfter (k + 1) ≤ transmitterAfter k :=
          transmitter_step_not_increase k
      _ ≤ 80 := ih

/-! ## Problem 14: Short-term facilitation and depression

At some synapses repeated spikes make the next response
bigger for a short time: facilitation. At others repeated
spikes make the next response smaller: depression. In this
textbook model a facilitating response starts at 5 units
and grows by 5 units per spike, while a depressing response
starts at 64 units and halves at each spike.
-/

/-- Facilitating response amplitude after `n` spikes. -/
def facilitatedResponse (n : Nat) : Nat := 5 * (n + 1)

/-- Depressing response amplitude after `n` spikes,
    starting from 64 units and halving each spike. -/
def depressedResponse : Nat → Nat
  | 0 => 64
  | n + 1 => depressedResponse n / 2

theorem facilitatedResponse_zero : facilitatedResponse 0 = 5 := rfl

theorem facilitatedResponse_one : facilitatedResponse 1 = 10 := rfl

theorem facilitatedResponse_step (n : Nat) :
    facilitatedResponse (n + 1) = facilitatedResponse n + 5 := by
  unfold facilitatedResponse; omega

theorem facilitated_grows (n : Nat) :
    facilitatedResponse n < facilitatedResponse (n + 1) := by
  rw [facilitatedResponse_step]; omega

theorem depressedResponse_zero : depressedResponse 0 = 64 := rfl

theorem depressedResponse_one : depressedResponse 1 = 32 := rfl

theorem depressed_step_not_increase (n : Nat) :
    depressedResponse (n + 1) ≤ depressedResponse n := by
  show depressedResponse n / 2 ≤ depressedResponse n
  exact Nat.div_le_self _ _

theorem depressedResponse_le_start (n : Nat) : depressedResponse n ≤ 64 := by
  induction n with
  | zero => exact Nat.le_refl 64
  | succ k ih =>
    calc depressedResponse (k + 1) ≤ depressedResponse k :=
          depressed_step_not_increase k
      _ ≤ 64 := ih

/-! ## Problem 15: Spike timing dependent plasticity window

A synapse strengthens when the presynaptic spike comes
just before the postsynaptic spike, and weakens when the
order is reversed. The change only happens inside a timing
window of 20 milliseconds. In this textbook model a
pre-before-post timing inside the window gives +10 units
and a post-before-pre timing gives -10 units, with the
sign set by the order alone.
-/

/-- Half width of the STDP timing window, in milliseconds. -/
def stdpWindowMs : Nat := 20

/-- Weight change for a spike timing difference `dt`
    (pre time minus post convention here: positive means
    pre before post), in units. -/
def stdpChange (dt : Int) : Int :=
  if 0 < dt then 10 else if dt < 0 then -10 else 0

/-- Whether a timing difference lies inside the window. -/
def inStdpWindow (dt : Int) : Prop := dt.natAbs ≤ stdpWindowMs

theorem stdpWindow_eq : stdpWindowMs = 20 := rfl

theorem stdpChange_of_pos (dt : Int) (h : 0 < dt) : stdpChange dt = 10 := by
  unfold stdpChange
  rw [ite_eq_left h]

theorem stdpChange_of_neg (dt : Int) (h : dt < 0) : stdpChange dt = -10 := by
  unfold stdpChange
  rw [ite_eq_right (by omega : ¬ (0 : Int) < dt), ite_eq_left h]

theorem stdpChange_zero : stdpChange 0 = 0 := by
  unfold stdpChange
  rw [ite_eq_right (by omega : ¬ (0 : Int) < 0),
    ite_eq_right (by omega : ¬ (0 : Int) < 0)]

theorem stdpChange_five : stdpChange 5 = 10 := by
  exact stdpChange_of_pos 5 (by omega)

theorem stdpChange_neg_five : stdpChange (-5) = -10 := by
  exact stdpChange_of_neg (-5) (by omega)

theorem inWindow_twenty : inStdpWindow 20 := by
  unfold inStdpWindow stdpWindowMs; decide

theorem not_inWindow_twentyone : ¬ inStdpWindow 21 := by
  unfold inStdpWindow stdpWindowMs; decide

/-! ## Problem 16: Feedforward and feedback motifs

In a feedforward motif the signal flows one way through a
chain and never returns: the motif has no loops. In a
feedback motif the signal returns to an earlier node, so
the motif has a loop and the returning signal arrives
later than the feedforward signal over the same chain.
In this textbook model each hop costs 2 time units and a
feedback return adds 5 extra time units.
-/

/-- Delay of a feedforward chain of `hops` hops. -/
def feedforwardDelay (hops : Nat) : Nat := hops * 2

/-- Delay around a feedback loop of `hops` hops. -/
def feedbackDelay (hops : Nat) : Nat := hops * 2 + 5

/-- Number of loops in a feedforward motif. -/
def feedforwardLoops : Nat := 0

/-- Number of loops in a feedback motif. -/
def feedbackLoops : Nat := 1

theorem feedforwardDelay_zero : feedforwardDelay 0 = 0 := rfl

theorem feedforwardDelay_step (n : Nat) :
    feedforwardDelay (n + 1) = feedforwardDelay n + 2 := by
  unfold feedforwardDelay; omega

theorem feedforwardLoops_zero : feedforwardLoops = 0 := rfl

theorem feedbackLoops_pos : 0 < feedbackLoops := by
  unfold feedbackLoops; omega

theorem feedback_has_more_loops : feedforwardLoops < feedbackLoops := by
  unfold feedforwardLoops feedbackLoops; omega

theorem feedbackDelay_eq (n : Nat) :
    feedbackDelay n = feedforwardDelay n + 5 := by
  unfold feedbackDelay feedforwardDelay; omega

theorem feedback_arrives_later (n : Nat) :
    feedforwardDelay n < feedbackDelay n := by
  rw [feedbackDelay_eq]; omega

/-! ## Problem 17: Lateral inhibition sharpens a signal

A neuron inhibits its neighbours, so each neuron's output
is its own input minus its neighbour's input. A peak neuron
with a weak neighbour keeps a positive output, a flank
neuron next to the peak is pushed negative, and the gap
between peak and flank outputs is twice the gap between
their inputs: the contrast is sharpened.
-/

/-- Output of a neuron with self input `self` whose
    neighbour has input `neighbor`, in units. -/
def lateralOutput (self neighbor : Nat) : Int :=
  (self : Int) - (neighbor : Int)

theorem lateralOutput_eq (a b : Nat) :
    lateralOutput a b = (a : Int) - (b : Int) := rfl

theorem lateralOutput_self (n : Nat) : lateralOutput n n = 0 := by
  unfold lateralOutput; omega

theorem peak_output_positive : lateralOutput 10 4 = 6 := by
  unfold lateralOutput; decide

theorem flank_output_negative : lateralOutput 4 10 = -6 := by
  unfold lateralOutput; decide

theorem lateralOutput_mono_self (a₁ a₂ b : Nat) (h : a₁ ≤ a₂) :
    lateralOutput a₁ b ≤ lateralOutput a₂ b := by
  unfold lateralOutput; omega

theorem contrast_sharpened (a b : Nat) :
    lateralOutput a b - lateralOutput b a = 2 * ((a : Int) - (b : Int)) := by
  unfold lateralOutput; omega

/-! ## Problem 18: Oscillation from an inhibition loop

Two neurons that inhibit each other cannot both stay active:
when one is active it suppresses the other, and when the
suppressed neuron recovers it suppresses the first in turn.
The loop therefore alternates. In this textbook model the
activity of the first neuron at step `n` is 1 on even steps
and 0 on odd steps, so the activity has period two and
never settles to a constant value.
-/

/-- Activity of the first neuron in the inhibition loop at
    step `n`: 1 when `n` is even, 0 when `n` is odd. -/
def loopActivity (n : Nat) : Nat := 1 - n % 2

theorem loopActivity_zero : loopActivity 0 = 1 := rfl

theorem loopActivity_one : loopActivity 1 = 0 := rfl

theorem loopActivity_two : loopActivity 2 = 1 := rfl

/-- The loop activity is always 0 or 1. -/
theorem loopActivity_le_one (n : Nat) : loopActivity n ≤ 1 := by
  unfold loopActivity; omega

/-- The activity repeats after two steps: the loop has period two. -/
theorem loopActivity_period_two (n : Nat) :
    loopActivity (n + 2) = loopActivity n := by
  unfold loopActivity; omega

/-- Consecutive steps always differ: the loop never settles. -/
theorem loopActivity_alternates (n : Nat) :
    loopActivity (n + 1) ≠ loopActivity n := by
  unfold loopActivity; omega

/-- Exactly one of two consecutive steps is active, so the
    two consecutive activities sum to 1. -/
theorem loopActivity_sum_step (n : Nat) :
    loopActivity n + loopActivity (n + 1) = 1 := by
  unfold loopActivity; omega

/-- After an even number of steps the first neuron is active again. -/
theorem loopActivity_even (k : Nat) : loopActivity (2 * k) = 1 := by
  unfold loopActivity; omega

/-! ## Problem 19: Network synchrony threshold

A network of coupled neurons synchronises only when the
coupling between them is strong enough. Below a threshold
coupling the neurons drift apart, and at or above the
threshold they lock together. In this textbook model the
threshold coupling is 5 units, synchrony is monotone in
the coupling, and stronger coupling never breaks synchrony.
-/

/-- Coupling strength needed for the network to synchronise. -/
def syncThreshold : Nat := 5

/-- Whether a network with coupling `c` is synchronised. -/
def isSynchronised (c : Nat) : Prop := syncThreshold ≤ c

theorem syncThreshold_eq : syncThreshold = 5 := rfl

/-- A coupling below the threshold does not synchronise. -/
theorem not_synchronised_below (c : Nat) (h : c < syncThreshold) :
    ¬ isSynchronised c := by
  unfold isSynchronised; omega

theorem not_synchronised_four : ¬ isSynchronised 4 := by
  unfold isSynchronised syncThreshold; omega

/-- A coupling at the threshold synchronises. -/
theorem synchronised_at_threshold : isSynchronised syncThreshold := by
  unfold isSynchronised; exact Nat.le_refl _

theorem synchronised_five : isSynchronised 5 := by
  unfold isSynchronised syncThreshold; omega

/-- A coupling above the threshold synchronises. -/
theorem synchronised_of_le (c : Nat) (h : syncThreshold ≤ c) :
    isSynchronised c := h

/-- Synchrony is monotone: if a coupling synchronises, any
    stronger coupling synchronises too. -/
theorem synchronised_mono (c₁ c₂ : Nat) (h : c₁ ≤ c₂)
    (hs : isSynchronised c₁) : isSynchronised c₂ := by
  unfold isSynchronised at *; omega

/-! ## Problem 20: Small world path length

In a regular lattice each node connects only to its near
neighbours, so the typical path between two nodes is long.
Adding a few long range shortcuts makes a small world
network, where the typical path is much shorter. In this
textbook model the lattice path over `n` nodes is `n / 2`
steps and the small world path is `n / 4` steps, so the
small world path is never longer and is strictly shorter
for networks of at least two nodes.
-/

/-- Typical path length in a regular lattice of `n` nodes. -/
def latticePath (n : Nat) : Nat := n / 2

/-- Typical path length in a small world network of `n` nodes. -/
def smallWorldPath (n : Nat) : Nat := n / 4

theorem latticePath_twenty : latticePath 20 = 10 := rfl

theorem smallWorldPath_twenty : smallWorldPath 20 = 5 := rfl

theorem smallWorld_twenty_shorter :
    smallWorldPath 20 < latticePath 20 := by
  unfold smallWorldPath latticePath; omega

/-- The small world path is never longer than the lattice path. -/
theorem smallWorld_le_lattice (n : Nat) :
    smallWorldPath n ≤ latticePath n := by
  unfold smallWorldPath latticePath; omega

/-- For at least two nodes the small world path is strictly
    shorter than the lattice path. -/
theorem smallWorld_shorter (n : Nat) (h : 2 ≤ n) :
    smallWorldPath n < latticePath n := by
  unfold smallWorldPath latticePath; omega

/-- The small world path is monotone in the network size. -/
theorem smallWorldPath_mono (a b : Nat) (h : a ≤ b) :
    smallWorldPath a ≤ smallWorldPath b := by
  unfold smallWorldPath; exact Nat.div_le_div_right h

/-- The lattice path is monotone in the network size. -/
theorem latticePath_mono (a b : Nat) (h : a ≤ b) :
    latticePath a ≤ latticePath b := by
  unfold latticePath; exact Nat.div_le_div_right h

/-! ## Problem 21: Firing rate from input, the f-I curve

A neuron fires only when its input current passes the
rheobase. Above that point the firing rate grows with the
current: each extra unit of current adds one unit of rate.
In this textbook model the rheobase is 10 units and the
firing rate is the current minus the rheobase, with the
rate staying at zero at or below the rheobase.
-/

/-- Smallest input current that makes the neuron fire. -/
def rheobase : Nat := 10

/-- Firing rate for an input current, in spikes per second:
    the current above the rheobase, or zero below it. -/
def firingRate (current : Nat) : Nat := current - rheobase

theorem rheobase_eq : rheobase = 10 := rfl

theorem firingRate_eq (i : Nat) : firingRate i = i - 10 := rfl

theorem firingRate_twenty : firingRate 20 = 10 := rfl

theorem firingRate_fifteen : firingRate 15 = 5 := rfl

/-- At or below the rheobase the neuron does not fire. -/
theorem firingRate_zero_of_le (i : Nat) (h : i ≤ rheobase) :
    firingRate i = 0 := by
  unfold firingRate; omega

theorem firingRate_at_rheobase : firingRate rheobase = 0 := rfl

/-- Above the rheobase the neuron fires at a positive rate. -/
theorem firingRate_pos_of_gt (i : Nat) (h : rheobase < i) :
    0 < firingRate i := by
  unfold firingRate; omega

/-- The firing rate is monotone in the input current. -/
theorem firingRate_mono (a b : Nat) (h : a ≤ b) :
    firingRate a ≤ firingRate b := by
  unfold firingRate; omega

/-- Above the rheobase, one more unit of current adds
    exactly one unit of firing rate. -/
theorem firingRate_step (i : Nat) (h : rheobase ≤ i) :
    firingRate (i + 1) = firingRate i + 1 := by
  unfold firingRate; omega

/-! ## Problem 22: Balance of excitation and inhibition

A circuit stays stable when excitation and inhibition
balance. In this textbook model the net drive is the
excitatory count minus the inhibitory count, the circuit
is balanced exactly when the two counts are equal, an
excess of excitation gives a positive net drive, and an
excess of inhibition gives a negative net drive.
-/

/-- Net drive from `e` excitatory and `i` inhibitory inputs. -/
def eiNet (e i : Nat) : Int := (e : Int) - (i : Int)

/-- Whether excitation and inhibition are balanced. -/
def isBalancedEI (e i : Nat) : Prop := e = i

theorem eiNet_eq (e i : Nat) : eiNet e i = (e : Int) - (i : Int) := rfl

theorem balanced_self (n : Nat) : isBalancedEI n n := rfl

theorem balanced_symmetric (e i : Nat) (h : isBalancedEI e i) :
    isBalancedEI i e := h.symm

/-- A balanced circuit has zero net drive. -/
theorem eiNet_balanced_zero (e i : Nat) (h : isBalancedEI e i) :
    eiNet e i = 0 := by
  unfold eiNet isBalancedEI at *; omega

/-- Balance is exactly the case of zero net drive. -/
theorem balanced_iff_net_zero (e i : Nat) :
    isBalancedEI e i ↔ eiNet e i = 0 := by
  unfold eiNet isBalancedEI; constructor <;> intro h <;> omega

/-- An excess of excitation gives a positive net drive. -/
theorem eiNet_positive_of_excess (e i : Nat) (h : i < e) :
    0 < eiNet e i := by
  unfold eiNet; omega

/-- An excess of inhibition gives a negative net drive. -/
theorem eiNet_negative_of_excess (e i : Nat) (h : e < i) :
    eiNet e i < 0 := by
  unfold eiNet; omega

theorem eiNet_ten_six : eiNet 10 6 = 4 := by
  unfold eiNet; decide

theorem eiNet_six_ten : eiNet 6 10 = -4 := by
  unfold eiNet; decide

/-- Adding the same number of excitatory and inhibitory
    inputs preserves balance. -/
theorem balanced_add_equal (e i k : Nat) (h : isBalancedEI e i) :
    isBalancedEI (e + k) (i + k) := by
  unfold isBalancedEI at *; omega

/-! ## Problem 23: Retina centre-surround response

A retinal ganglion cell is excited by light in the centre
of its receptive field and inhibited by light in the
surround. In this textbook model the response is the
centre light minus the surround light, so uniform light
gives no response, a bright centre on a dark surround
gives a positive response, and a dark centre on a bright
surround gives a negative response.
-/

/-- Response to centre light `centre` and surround light
    `surround`, in units. -/
def centreSurroundResponse (centre surround : Nat) : Int :=
  (centre : Int) - (surround : Int)

theorem centreSurround_eq (c s : Nat) :
    centreSurroundResponse c s = (c : Int) - (s : Int) := rfl

/-- Uniform light gives no response: centre and surround cancel. -/
theorem uniform_light_no_response (n : Nat) :
    centreSurroundResponse n n = 0 := by
  unfold centreSurroundResponse; omega

/-- A bright centre on a dark surround gives a positive response. -/
theorem bright_centre_positive (c s : Nat) (h : s < c) :
    0 < centreSurroundResponse c s := by
  unfold centreSurroundResponse; omega

/-- A dark centre on a bright surround gives a negative response. -/
theorem dark_centre_negative (c s : Nat) (h : c < s) :
    centreSurroundResponse c s < 0 := by
  unfold centreSurroundResponse; omega

theorem centreSurround_ten_three : centreSurroundResponse 10 3 = 7 := by
  unfold centreSurroundResponse; decide

theorem centreSurround_three_ten : centreSurroundResponse 3 10 = -7 := by
  unfold centreSurroundResponse; decide

/-- Swapping centre and surround reverses the sign of the response. -/
theorem centreSurround_swap (c s : Nat) :
    centreSurroundResponse s c = - centreSurroundResponse c s := by
  unfold centreSurroundResponse; omega

/-- The response is monotone in the centre light. -/
theorem centreSurround_mono_centre (c₁ c₂ s : Nat) (h : c₁ ≤ c₂) :
    centreSurroundResponse c₁ s ≤ centreSurroundResponse c₂ s := by
  unfold centreSurroundResponse; omega

/-- The response falls as the surround light grows. -/
theorem centreSurround_anti_surround (c s₁ s₂ : Nat) (h : s₁ ≤ s₂) :
    centreSurroundResponse c s₂ ≤ centreSurroundResponse c s₁ := by
  unfold centreSurroundResponse; omega

/-! ## Problem 24: Tonotopic map in hearing

The cochlea maps frequency to place: high frequencies
act at the base, near the start, and low frequencies act
at the apex, at the far end. In this textbook model the
frequency level runs from 0 to 100 and the position from
the base is 100 minus the frequency level, so a higher
frequency sits strictly closer to the base.
-/

/-- Position from the base for a frequency level, in units. -/
def tonotopicPosition (freq : Nat) : Nat := 100 - freq

theorem tonotopicPosition_eq (f : Nat) : tonotopicPosition f = 100 - f := rfl

theorem tonotopicPosition_low : tonotopicPosition 20 = 80 := rfl

theorem tonotopicPosition_high : tonotopicPosition 80 = 20 := rfl

/-- A low frequency acts far from the base, near the apex. -/
theorem low_freq_near_apex : tonotopicPosition 80 < tonotopicPosition 20 := by
  unfold tonotopicPosition; omega

/-- A higher frequency sits closer to the base. -/
theorem higher_freq_closer_to_base (f₁ f₂ : Nat) (h : f₁ < f₂)
    (h₂ : f₂ ≤ 100) :
    tonotopicPosition f₂ < tonotopicPosition f₁ := by
  unfold tonotopicPosition; omega

/-- The map is order reversing: a frequency that is no
    higher sits no closer to the base. -/
theorem tonotopicPosition_antitone (f₁ f₂ : Nat) (h : f₁ ≤ f₂)
    (h₂ : f₂ ≤ 100) :
    tonotopicPosition f₂ ≤ tonotopicPosition f₁ := by
  unfold tonotopicPosition; omega

/-- Equal frequencies map to the same place. -/
theorem tonotopicPosition_congr (f₁ f₂ : Nat) (h : f₁ = f₂) :
    tonotopicPosition f₁ = tonotopicPosition f₂ := by
  rw [h]

/-- The highest frequency level maps to the base itself. -/
theorem tonotopicPosition_top : tonotopicPosition 100 = 0 := rfl

/-- The lowest frequency level maps to the far end. -/
theorem tonotopicPosition_bottom : tonotopicPosition 0 = 100 := rfl

/-! ## Problem 25: Touch receptor density map

Touch receptors are packed densely where fine touch
matters and sparsely elsewhere: the fingertip has the
highest density, the palm less, and the back least. In
this textbook model the densities per unit area are 100
at the fingertip, 50 at the palm, and 10 at the back, and
the two point threshold is 1000 divided by the density,
so a denser site tells two close points apart.
-/

/-- Receptor density at the fingertip, per unit area. -/
def fingertipDensity : Nat := 100

/-- Receptor density at the palm, per unit area. -/
def palmDensity : Nat := 50

/-- Receptor density at the back, per unit area. -/
def backDensity : Nat := 10

/-- Density map by site: 0 is the fingertip, 1 is the
    palm, and any other site is the back. -/
def touchSiteDensity : Nat → Nat
  | 0 => fingertipDensity
  | 1 => palmDensity
  | _ => backDensity

/-- Two point threshold for a receptor density: the
    smallest separation, in scaled units, that the site
    can tell apart. -/
def twoPointThreshold (density : Nat) : Nat := 1000 / density

theorem fingertipDensity_eq : fingertipDensity = 100 := rfl

theorem palmDensity_eq : palmDensity = 50 := rfl

theorem backDensity_eq : backDensity = 10 := rfl

theorem touchSiteDensity_fingertip : touchSiteDensity 0 = 100 := rfl

theorem touchSiteDensity_palm : touchSiteDensity 1 = 50 := rfl

theorem touchSiteDensity_back : touchSiteDensity 2 = 10 := rfl

/-- The fingertip is the densest of the three sites. -/
theorem fingertip_densest :
    backDensity < palmDensity ∧ palmDensity < fingertipDensity := by
  unfold backDensity palmDensity fingertipDensity
  constructor <;> omega

/-- Density falls from fingertip to palm to back. -/
theorem touch_density_falls :
    touchSiteDensity 2 < touchSiteDensity 1 ∧
    touchSiteDensity 1 < touchSiteDensity 0 := by
  constructor <;> decide

theorem twoPointThreshold_fingertip :
    twoPointThreshold fingertipDensity = 10 := rfl

theorem twoPointThreshold_palm :
    twoPointThreshold palmDensity = 20 := rfl

theorem twoPointThreshold_back :
    twoPointThreshold backDensity = 100 := rfl

/-- The densest site has the smallest two point threshold:
    it tells the closest points apart. -/
theorem fingertip_threshold_smallest :
    twoPointThreshold fingertipDensity < twoPointThreshold palmDensity ∧
    twoPointThreshold palmDensity < twoPointThreshold backDensity := by
  rw [twoPointThreshold_fingertip, twoPointThreshold_palm,
    twoPointThreshold_back]
  constructor <;> omega

/-- A denser site never has a larger two point threshold. -/
theorem twoPointThreshold_antitone (d₁ d₂ : Nat) (h : d₁ ≤ d₂)
    (hd : 0 < d₁) :
    twoPointThreshold d₂ ≤ twoPointThreshold d₁ := by
  unfold twoPointThreshold
  exact Nat.div_le_div_left h hd

/-! ## Problem 26: Olfactory receptor code

An odorant is coded by the pattern of receptor types it
activates, not by one receptor alone. Each receptor type
is either active or inactive for a given odorant, so with
`n` receptor types there are `2^n` possible patterns, in
this textbook model counted by doubling for each added
type. A single odorant's code is the weighted sum of its
four receptor activities, with weights 1, 2, 4, and 8, so
different activation patterns give different codes.
-/

/-- Number of possible activation patterns for `n`
    receptor types: one pattern with no types, and twice
    as many each time a type is added. -/
def olfactoryCodeCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * olfactoryCodeCount n

/-- Code of one odorant from its four receptor activities
    (each 0 or 1), with weights 1, 2, 4, and 8. -/
def odorantCode (a b c d : Nat) : Nat := a + 2 * b + 4 * c + 8 * d

theorem olfactoryCodeCount_zero : olfactoryCodeCount 0 = 1 := rfl

theorem olfactoryCodeCount_one : olfactoryCodeCount 1 = 2 := rfl

theorem olfactoryCodeCount_three : olfactoryCodeCount 3 = 8 := rfl

theorem olfactoryCodeCount_four : olfactoryCodeCount 4 = 16 := rfl

theorem olfactoryCodeCount_step (n : Nat) :
    olfactoryCodeCount (n + 1) = 2 * olfactoryCodeCount n := rfl

/-- Adding a receptor type strictly grows the code space. -/
theorem olfactoryCodeCount_grows (n : Nat) :
    olfactoryCodeCount n < olfactoryCodeCount (n + 1) := by
  have h : 0 < olfactoryCodeCount n := by
    induction n with
    | zero => exact Nat.one_pos
    | succ k ih => show 0 < 2 * olfactoryCodeCount k; omega
  show olfactoryCodeCount n < 2 * olfactoryCodeCount n; omega

/-- The code space never shrinks as receptor types are added. -/
theorem olfactoryCodeCount_mono (n : Nat) :
    olfactoryCodeCount n ≤ olfactoryCodeCount (n + 1) := by
  exact Nat.le_of_lt (olfactoryCodeCount_grows n)

theorem odorantCode_none : odorantCode 0 0 0 0 = 0 := rfl

theorem odorantCode_first_only : odorantCode 1 0 0 0 = 1 := rfl

theorem odorantCode_second_only : odorantCode 0 1 0 0 = 2 := rfl

theorem odorantCode_all : odorantCode 1 1 1 1 = 15 := rfl

/-- Two odorants that differ only in the first receptor
    have different codes: the pattern, not one receptor
    alone in isolation, is still read off the code. -/
theorem odorantCode_first_distinguishes :
    odorantCode 1 0 0 0 ≠ odorantCode 0 0 0 0 := by decide

/-- Activating one more receptor never lowers the code. -/
theorem odorantCode_mono_first (a₁ a₂ b c d : Nat) (h : a₁ ≤ a₂) :
    odorantCode a₁ b c d ≤ odorantCode a₂ b c d := by
  unfold odorantCode; omega

/-! ## Problem 27: Colour opponent channels

Colour is coded by opponent channels that subtract one
cone signal from another: the red-green channel is the
red signal minus the green signal, and the blue-yellow
channel is the blue signal minus the yellow signal. A
channel is positive when its first colour wins, negative
when the opposing colour wins, and zero when the two
signals balance, and swapping the inputs reverses the sign.
-/

/-- Red-green opponent channel: red minus green, in units. -/
def redGreenChannel (red green : Nat) : Int := (red : Int) - (green : Int)

/-- Blue-yellow opponent channel: blue minus yellow, in units. -/
def blueYellowChannel (blue yellow : Nat) : Int :=
  (blue : Int) - (yellow : Int)

theorem redGreenChannel_eq (r g : Nat) :
    redGreenChannel r g = (r : Int) - (g : Int) := rfl

theorem blueYellowChannel_eq (b y : Nat) :
    blueYellowChannel b y = (b : Int) - (y : Int) := rfl

/-- Balanced red and green signals give a zero channel. -/
theorem redGreen_balanced (n : Nat) : redGreenChannel n n = 0 := by
  unfold redGreenChannel; omega

theorem blueYellow_balanced (n : Nat) : blueYellowChannel n n = 0 := by
  unfold blueYellowChannel; omega

/-- The red-green channel is positive exactly when red wins. -/
theorem redGreen_positive_iff (r g : Nat) :
    0 < redGreenChannel r g ↔ g < r := by
  unfold redGreenChannel; constructor <;> intro h <;> omega

/-- The blue-yellow channel is negative when yellow wins. -/
theorem blueYellow_negative_of_yellow_wins (b y : Nat) (h : b < y) :
    blueYellowChannel b y < 0 := by
  unfold blueYellowChannel; omega

theorem redGreen_ten_four : redGreenChannel 10 4 = 6 := by
  unfold redGreenChannel; decide

theorem blueYellow_four_ten : blueYellowChannel 4 10 = -6 := by
  unfold blueYellowChannel; decide

/-- Swapping the inputs of an opponent channel reverses its sign. -/
theorem redGreen_swap (r g : Nat) :
    redGreenChannel g r = - redGreenChannel r g := by
  unfold redGreenChannel; omega

theorem blueYellow_swap (b y : Nat) :
    blueYellowChannel y b = - blueYellowChannel b y := by
  unfold blueYellowChannel; omega

/-- The red-green channel is monotone in the red signal. -/
theorem redGreen_mono_red (r₁ r₂ g : Nat) (h : r₁ ≤ r₂) :
    redGreenChannel r₁ g ≤ redGreenChannel r₂ g := by
  unfold redGreenChannel; omega

/-! ## Problem 28: Motion direction tuning

A motion sensitive neuron fires most for movement in its
preferred direction and less as the movement direction
turns away from the preferred one. In this textbook model
the direction difference runs from 0 (preferred) to 100
(the opposite direction, in scaled units) and the response
is 100 minus the difference, so the response is largest
at the preferred direction, zero in the opposite
direction, and never grows as the difference grows.
-/

/-- Response to a direction difference from the preferred
    direction, in scaled units from 0 to 100. -/
def motionResponse (diff : Nat) : Nat := 100 - diff

theorem motionResponse_eq (d : Nat) : motionResponse d = 100 - d := rfl

/-- The response is largest, 100, at the preferred direction. -/
theorem motionResponse_preferred : motionResponse 0 = 100 := rfl

/-- The response is zero for the opposite direction. -/
theorem motionResponse_opposite : motionResponse 100 = 0 := rfl

theorem motionResponse_quarter : motionResponse 25 = 75 := rfl

/-- A smaller direction difference gives a response at
    least as large: tuning falls away from the preference. -/
theorem motionResponse_antitone (d₁ d₂ : Nat) (h : d₁ ≤ d₂)
    (h₂ : d₂ ≤ 100) :
    motionResponse d₂ ≤ motionResponse d₁ := by
  unfold motionResponse; omega

/-- A strictly smaller difference, inside the range, gives
    a strictly larger response. -/
theorem motion_tuning_prefers_closer (d₁ d₂ : Nat) (h : d₁ < d₂)
    (h₂ : d₂ ≤ 100) :
    motionResponse d₂ < motionResponse d₁ := by
  unfold motionResponse; omega

/-- No direction gives a larger response than the preferred one. -/
theorem motionResponse_le_preferred (d : Nat) :
    motionResponse d ≤ motionResponse 0 := by
  unfold motionResponse; omega

/-- The preferred direction beats the opposite direction. -/
theorem motion_preferred_beats_opposite :
    motionResponse 100 < motionResponse 0 := by
  unfold motionResponse; omega

/-! ## Problem 29: Sensory adaptation decay

Under a constant stimulus a sensory neuron's response
decays over time: it adapts. In this textbook model the
response starts at 96 units and halves at each step, giving
48, 24, 12, and so on. The response never rises, never
exceeds its starting value, and the first step already
drops it strictly.
-/

/-- Adapted response after `n` steps of a constant
    stimulus, starting from 96 units and halving each step. -/
def adaptedResponse : Nat → Nat
  | 0 => 96
  | n + 1 => adaptedResponse n / 2

theorem adaptedResponse_zero : adaptedResponse 0 = 96 := rfl

theorem adaptedResponse_one : adaptedResponse 1 = 48 := rfl

theorem adaptedResponse_two : adaptedResponse 2 = 24 := rfl

theorem adaptedResponse_three : adaptedResponse 3 = 12 := rfl

theorem adaptedResponse_four : adaptedResponse 4 = 6 := rfl

/-- Each adaptation step never raises the response. -/
theorem adapted_step_not_increase (n : Nat) :
    adaptedResponse (n + 1) ≤ adaptedResponse n := by
  show adaptedResponse n / 2 ≤ adaptedResponse n
  exact Nat.div_le_self _ _

/-- Adaptation strictly lowers the response at the first step. -/
theorem adaptation_decays : adaptedResponse 1 < adaptedResponse 0 := by
  decide

/-- The adapted response never exceeds the starting response. -/
theorem adaptedResponse_le_start (n : Nat) : adaptedResponse n ≤ 96 := by
  induction n with
  | zero => exact Nat.le_refl 96
  | succ k ih =>
    calc adaptedResponse (k + 1) ≤ adaptedResponse k :=
          adapted_step_not_increase k
      _ ≤ 96 := ih

/-- After enough steps the response falls below half its start. -/
theorem adaptedResponse_two_below_half :
    adaptedResponse 2 < adaptedResponse 0 / 2 + 1 := by decide

/-! ## Problem 30: Motor unit size order

Motor units are recruited in size order, the size
principle: the smallest units, with the fewest fibres and
the smallest force, are recruited first, then medium
units, then the largest units last. In this textbook
model the small unit has size 10 and force 10, the medium
unit has size 50 and force 50, and the large unit has
size 100 and force 100, and the drive needed to recruit
a unit grows with its size, so a drive that recruits a
large unit has already recruited the small one.
-/

/-- Size of the small motor unit, in fibres. -/
def smallUnitSize : Nat := 10

/-- Size of the medium motor unit, in fibres. -/
def mediumUnitSize : Nat := 50

/-- Size of the large motor unit, in fibres. -/
def largeUnitSize : Nat := 100

/-- Size by recruitment rank: 0 is small, 1 is medium,
    and any later rank is large. -/
def motorUnitSize : Nat → Nat
  | 0 => smallUnitSize
  | 1 => mediumUnitSize
  | _ => largeUnitSize

/-- Drive needed to recruit a unit of the given size:
    the threshold equals the size in this model. -/
def recruitmentThreshold (size : Nat) : Nat := size

/-- Whether a unit of the given size is recruited at
    the given drive. -/
def isRecruited (size drive : Nat) : Prop :=
  recruitmentThreshold size ≤ drive

theorem smallUnitSize_eq : smallUnitSize = 10 := rfl

theorem mediumUnitSize_eq : mediumUnitSize = 50 := rfl

theorem largeUnitSize_eq : largeUnitSize = 100 := rfl

theorem motorUnitSize_small : motorUnitSize 0 = 10 := rfl

theorem motorUnitSize_medium : motorUnitSize 1 = 50 := rfl

theorem motorUnitSize_large : motorUnitSize 2 = 100 := rfl

/-- Sizes rise in recruitment order: small, then medium,
    then large. -/
theorem motor_unit_size_order :
    smallUnitSize < mediumUnitSize ∧ mediumUnitSize < largeUnitSize := by
  unfold smallUnitSize mediumUnitSize largeUnitSize
  constructor <;> omega

/-- Recruitment thresholds rise with size. -/
theorem recruitment_threshold_order :
    recruitmentThreshold smallUnitSize < recruitmentThreshold mediumUnitSize ∧
    recruitmentThreshold mediumUnitSize < recruitmentThreshold largeUnitSize := by
  unfold recruitmentThreshold smallUnitSize mediumUnitSize largeUnitSize
  constructor <;> omega

/-- A larger unit needs at least as much drive to recruit. -/
theorem recruitmentThreshold_mono (s₁ s₂ : Nat) (h : s₁ ≤ s₂) :
    recruitmentThreshold s₁ ≤ recruitmentThreshold s₂ := by
  unfold recruitmentThreshold; exact h

/-- If a drive recruits a large unit, it recruits the
    small unit too: small units come first. -/
theorem recruited_large_implies_small (drive : Nat)
    (h : isRecruited largeUnitSize drive) :
    isRecruited smallUnitSize drive := by
  unfold isRecruited recruitmentThreshold largeUnitSize smallUnitSize at *
  omega

/-- If a drive recruits a medium unit, it recruits the
    small unit too. -/
theorem recruited_medium_implies_small (drive : Nat)
    (h : isRecruited mediumUnitSize drive) :
    isRecruited smallUnitSize drive := by
  unfold isRecruited recruitmentThreshold mediumUnitSize smallUnitSize at *
  omega

/-- A drive below the small threshold recruits no unit:
    the small unit itself is not recruited. -/
theorem not_recruited_below_small (drive : Nat)
    (h : drive < recruitmentThreshold smallUnitSize) :
    ¬ isRecruited smallUnitSize drive := by
  unfold isRecruited; omega

/-- The small unit is recruited at its own threshold. -/
theorem small_recruited_at_threshold :
    isRecruited smallUnitSize (recruitmentThreshold smallUnitSize) := by
  unfold isRecruited; exact Nat.le_refl _

/-! ## Problem 31: Reflex arc path

A reflex follows a fixed path: a sensory neuron carries
the signal in, an interneuron passes it on in the cord,
a motor neuron carries it out, and the effector muscle
responds. The stages come in that order, so the signal
reaches the sensory stage first and the effector last.
In this textbook model the arc has 4 stages and each
stage adds 1 time unit, so the whole arc takes 4 units
and a longer arc takes longer.
-/

/-- Stage index of the sensory neuron in the reflex arc. -/
def sensoryStage : Nat := 0

/-- Stage index of the interneuron in the reflex arc. -/
def interneuronStage : Nat := 1

/-- Stage index of the motor neuron in the reflex arc. -/
def motorStage : Nat := 2

/-- Stage index of the effector in the reflex arc. -/
def effectorStage : Nat := 3

/-- Number of stages in the reflex arc. -/
def reflexArcLength : Nat := 4

/-- Delay per stage of the reflex arc, in time units. -/
def reflexStageDelay : Nat := 1

/-- Total delay of an arc with `n` stages. -/
def reflexDelay (n : Nat) : Nat := n * reflexStageDelay

/-- Arrival time at the effector for a signal entering
    the arc at time `t`. -/
def reflexArrival (t : Nat) : Nat := t + reflexDelay reflexArcLength

theorem sensoryStage_eq : sensoryStage = 0 := rfl

theorem effectorStage_eq : effectorStage = 3 := rfl

theorem reflexArcLength_eq : reflexArcLength = 4 := rfl

/-- The stages come in path order: sensory, then
    interneuron, then motor, then effector. -/
theorem reflex_arc_path_order :
    sensoryStage < interneuronStage ∧ interneuronStage < motorStage ∧
    motorStage < effectorStage := by
  unfold sensoryStage interneuronStage motorStage effectorStage
  constructor
  · omega
  · constructor <;> omega

/-- The effector is the last stage of the arc. -/
theorem effector_is_last :
    effectorStage + 1 = reflexArcLength := rfl

theorem reflexDelay_eq (n : Nat) : reflexDelay n = n := by
  unfold reflexDelay reflexStageDelay; omega

theorem reflexDelay_arc : reflexDelay reflexArcLength = 4 := rfl

theorem reflexArrival_eq (t : Nat) : reflexArrival t = t + 4 := rfl

/-- The response comes strictly after the stimulus. -/
theorem reflexArrival_after (t : Nat) : t < reflexArrival t := by
  rw [reflexArrival_eq]; omega

/-- A longer arc takes longer: delays grow with stages. -/
theorem reflexDelay_mono (a b : Nat) (h : a ≤ b) :
    reflexDelay a ≤ reflexDelay b := by
  rw [reflexDelay_eq, reflexDelay_eq]; exact h

/-- A one stage arc is faster than the full four stage arc. -/
theorem short_arc_faster : reflexDelay 1 < reflexDelay reflexArcLength := by
  unfold reflexArcLength
  rw [reflexDelay_eq, reflexDelay_eq]; omega

/-! ## Problem 32: Cerebellar error correction

The cerebellum compares the intended movement with the
actual movement and uses the error, intended minus
actual, to correct the next movement. Adding the full
error to the actual movement reaches the target exactly.
Over repeated trials the remaining error falls: in this
textbook model the error starts at 80 units and halves
on each corrected trial, so it never rises and the first
correction already cuts it in half.
-/

/-- Movement error: intended minus actual, in units. -/
def movementError (intended actual : Int) : Int := intended - actual

/-- Corrected movement: actual movement plus the error. -/
def correctedMovement (intended actual : Int) : Int :=
  actual + movementError intended actual

/-- Error left after `n` corrected trials, starting from
    80 units and halving each trial. -/
def errorAfterTrials : Nat → Nat
  | 0 => 80
  | n + 1 => errorAfterTrials n / 2

theorem movementError_eq (i a : Int) :
    movementError i a = i - a := rfl

/-- No error when the movement matches the intention. -/
theorem movementError_self (x : Int) : movementError x x = 0 := by
  unfold movementError; omega

/-- Overshooting gives a negative error. -/
theorem movementError_negative_of_overshoot (i a : Int) (h : a > i) :
    movementError i a < 0 := by
  unfold movementError; omega

/-- Undershooting gives a positive error. -/
theorem movementError_positive_of_undershoot (i a : Int) (h : a < i) :
    0 < movementError i a := by
  unfold movementError; omega

/-- Correcting by the full error reaches the target. -/
theorem correction_reaches_target (i a : Int) :
    correctedMovement i a = i := by
  unfold correctedMovement movementError; omega

theorem errorAfterTrials_zero : errorAfterTrials 0 = 80 := rfl

theorem errorAfterTrials_one : errorAfterTrials 1 = 40 := rfl

theorem errorAfterTrials_two : errorAfterTrials 2 = 20 := rfl

theorem errorAfterTrials_three : errorAfterTrials 3 = 10 := rfl

/-- Each corrected trial never raises the error. -/
theorem error_step_not_increase (n : Nat) :
    errorAfterTrials (n + 1) ≤ errorAfterTrials n := by
  show errorAfterTrials n / 2 ≤ errorAfterTrials n
  exact Nat.div_le_self _ _

/-- The first correction strictly cuts the error. -/
theorem error_correction_reduces : errorAfterTrials 1 < errorAfterTrials 0 := by
  decide

/-- The error never exceeds its starting value. -/
theorem errorAfterTrials_le_start (n : Nat) : errorAfterTrials n ≤ 80 := by
  induction n with
  | zero => exact Nat.le_refl 80
  | succ k ih =>
    calc errorAfterTrials (k + 1) ≤ errorAfterTrials k :=
          error_step_not_increase k
      _ ≤ 80 := ih

/-! ## Problem 33: Hebbian weight change sign

Hebb's rule: cells that fire together wire together.
When the presynaptic and postsynaptic cells are active
with the same sign, the weight change is positive and
the synapse strengthens. When they are active with
opposite signs, the weight change is negative and the
synapse weakens. When either cell is silent, there is
no change. In this textbook model the change is +10
units in the strengthening case and -10 in the weakening
case, and the new weight is the old weight plus the change.
-/

/-- Hebbian weight change for presynaptic activity `pre`
    and postsynaptic activity `post`, in units. -/
def hebbianChange (pre post : Int) : Int :=
  if 0 < pre then
    (if 0 < post then 10 else if post < 0 then -10 else 0)
  else if pre < 0 then
    (if 0 < post then -10 else if post < 0 then 10 else 0)
  else 0

/-- New synaptic weight after a Hebbian update. -/
def hebbianWeight (weight pre post : Int) : Int :=
  weight + hebbianChange pre post

/-- Two positively active cells strengthen the synapse. -/
theorem hebbianChange_of_pos_pos (pre post : Int)
    (h₁ : 0 < pre) (h₂ : 0 < post) :
    hebbianChange pre post = 10 := by
  unfold hebbianChange
  rw [ite_eq_left h₁, ite_eq_left h₂]

/-- Two negatively active cells strengthen the synapse:
    the signs agree, so the change is positive. -/
theorem hebbianChange_of_neg_neg (pre post : Int)
    (h₁ : pre < 0) (h₂ : post < 0) :
    hebbianChange pre post = 10 := by
  unfold hebbianChange
  rw [ite_eq_right (by omega : ¬ (0 : Int) < pre), ite_eq_left h₁,
    ite_eq_right (by omega : ¬ (0 : Int) < post), ite_eq_left h₂]

/-- Opposite signs weaken the synapse. -/
theorem hebbianChange_of_pos_neg (pre post : Int)
    (h₁ : 0 < pre) (h₂ : post < 0) :
    hebbianChange pre post = -10 := by
  unfold hebbianChange
  rw [ite_eq_left h₁, ite_eq_right (by omega : ¬ (0 : Int) < post),
    ite_eq_left h₂]

theorem hebbianChange_of_neg_pos (pre post : Int)
    (h₁ : pre < 0) (h₂ : 0 < post) :
    hebbianChange pre post = -10 := by
  unfold hebbianChange
  rw [ite_eq_right (by omega : ¬ (0 : Int) < pre), ite_eq_left h₁,
    ite_eq_left h₂]

/-- A silent presynaptic cell gives no change. -/
theorem hebbianChange_of_pre_zero (post : Int) :
    hebbianChange 0 post = 0 := by
  unfold hebbianChange
  rw [ite_eq_right (by omega : ¬ (0 : Int) < 0),
    ite_eq_right (by omega : ¬ (0 : Int) < 0)]

/-- A silent postsynaptic cell gives no change. -/
theorem hebbianChange_of_post_zero (pre : Int) :
    hebbianChange pre 0 = 0 := by
  unfold hebbianChange
  by_cases h₁ : 0 < pre
  · rw [ite_eq_left h₁, ite_eq_right (by omega : ¬ (0 : Int) < 0),
      ite_eq_right (by omega : ¬ (0 : Int) < 0)]
  · by_cases h₂ : pre < 0
    · rw [ite_eq_right h₁, ite_eq_left h₂,
        ite_eq_right (by omega : ¬ (0 : Int) < 0),
        ite_eq_right (by omega : ¬ (0 : Int) < 0)]
    · have h₃ : pre = 0 := by omega
      rw [h₃]; exact hebbianChange_of_pre_zero 0

theorem hebbianChange_five_five : hebbianChange 5 5 = 10 := by
  exact hebbianChange_of_pos_pos 5 5 (by omega) (by omega)

theorem hebbianChange_five_neg : hebbianChange 5 (-5) = -10 := by
  exact hebbianChange_of_pos_neg 5 (-5) (by omega) (by omega)

/-- The sign rule: coactive cells give a positive change. -/
theorem hebbian_positive_of_coactive (pre post : Int)
    (h₁ : 0 < pre) (h₂ : 0 < post) :
    0 < hebbianChange pre post := by
  rw [hebbianChange_of_pos_pos pre post h₁ h₂]; omega

/-- Opposite activity gives a negative change. -/
theorem hebbian_negative_of_opposite (pre post : Int)
    (h₁ : 0 < pre) (h₂ : post < 0) :
    hebbianChange pre post < 0 := by
  rw [hebbianChange_of_pos_neg pre post h₁ h₂]; omega

/-- A strengthening update raises the weight by 10. -/
theorem hebbianWeight_strengthens (w pre post : Int)
    (h₁ : 0 < pre) (h₂ : 0 < post) :
    hebbianWeight w pre post = w + 10 := by
  unfold hebbianWeight
  rw [hebbianChange_of_pos_pos pre post h₁ h₂]

/-- A weakening update lowers the weight by 10. -/
theorem hebbianWeight_weakens (w pre post : Int)
    (h₁ : 0 < pre) (h₂ : post < 0) :
    hebbianWeight w pre post = w - 10 := by
  unfold hebbianWeight
  rw [hebbianChange_of_pos_neg pre post h₁ h₂]; omega

/-! ## Problem 34: Long-term potentiation persistence

After a brief high frequency stimulation, a synapse stays
stronger for a long time: long-term potentiation. In this
textbook model the weight is 10 units before induction,
jumps to 20 units after induction, and then stays at 20
units at every later time: the potentiation persists and
does not decay back to the baseline.
-/

/-- Synaptic weight before potentiation, in units. -/
def ltpBaselineWeight : Nat := 10

/-- Synaptic weight after potentiation, in units. -/
def ltpPotentiatedWeight : Nat := 20

/-- Weight at time `n`: the baseline at time 0, and the
    potentiated weight at every later time. -/
def ltpWeightAfter : Nat → Nat
  | 0 => ltpBaselineWeight
  | _ + 1 => ltpPotentiatedWeight

theorem ltpWeightAfter_zero : ltpWeightAfter 0 = 10 := rfl

theorem ltpWeightAfter_one : ltpWeightAfter 1 = 20 := rfl

theorem ltpWeightAfter_two : ltpWeightAfter 2 = 20 := rfl

theorem ltpWeightAfter_ten : ltpWeightAfter 10 = 20 := rfl

/-- Potentiation raises the weight above the baseline. -/
theorem ltp_potentiated_gt_baseline :
    ltpBaselineWeight < ltpPotentiatedWeight := by
  unfold ltpBaselineWeight ltpPotentiatedWeight; omega

/-- After induction the weight is the potentiated weight. -/
theorem ltp_persists (n : Nat) : ltpWeightAfter (n + 1) = 20 := rfl

/-- The potentiated weight is the same at any two later
    times: it persists without decay. -/
theorem ltp_persists_eq (m n : Nat) :
    ltpWeightAfter (m + 1) = ltpWeightAfter (n + 1) := by
  rw [ltp_persists, ltp_persists]

/-- Potentiation strictly raises the weight at the first step. -/
theorem ltp_raises_weight : ltpWeightAfter 0 < ltpWeightAfter 1 := by
  decide

/-- The weight never falls below its baseline. -/
theorem ltpWeightAfter_ge_baseline (n : Nat) :
    ltpBaselineWeight ≤ ltpWeightAfter n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ k => rw [ltp_persists]; unfold ltpBaselineWeight; omega

/-- Once potentiated, the weight never returns to baseline. -/
theorem ltp_never_returns (n : Nat) :
    ltpBaselineWeight < ltpWeightAfter (n + 1) := by
  rw [ltp_persists]; unfold ltpBaselineWeight; omega

/-! ## Problem 35: Reward prediction error signal

Dopamine neurons signal the reward prediction error: the
reward received minus the reward predicted. A better than
expected reward gives a positive signal, a worse than
expected reward gives a negative signal, and a fully
predicted reward gives no signal at all.
-/

/-- Reward prediction error: received minus predicted,
    in units. -/
def rewardPredictionError (received predicted : Int) : Int :=
  received - predicted

theorem rewardPredictionError_eq (r p : Int) :
    rewardPredictionError r p = r - p := rfl

/-- A fully predicted reward gives no signal. -/
theorem rpe_zero_of_predicted (r : Int) :
    rewardPredictionError r r = 0 := by
  unfold rewardPredictionError; omega

/-- A better than expected reward gives a positive signal. -/
theorem rpe_positive_of_better (r p : Int) (h : p < r) :
    0 < rewardPredictionError r p := by
  unfold rewardPredictionError; omega

/-- A worse than expected reward gives a negative signal. -/
theorem rpe_negative_of_worse (r p : Int) (h : r < p) :
    rewardPredictionError r p < 0 := by
  unfold rewardPredictionError; omega

/-- The signal is positive exactly when the reward beats
    the prediction. -/
theorem rpe_positive_iff (r p : Int) :
    0 < rewardPredictionError r p ↔ p < r := by
  unfold rewardPredictionError; constructor <;> intro h <;> omega

theorem rpe_ten_four : rewardPredictionError 10 4 = 6 := by
  unfold rewardPredictionError; decide

theorem rpe_four_ten : rewardPredictionError 4 10 = -6 := by
  unfold rewardPredictionError; decide

/-- Swapping received and predicted reverses the sign. -/
theorem rpe_swap (r p : Int) :
    rewardPredictionError p r = - rewardPredictionError r p := by
  unfold rewardPredictionError; omega

/-- A larger reward, at a fixed prediction, gives a
    signal at least as large. -/
theorem rpe_mono_received (r₁ r₂ p : Int) (h : r₁ ≤ r₂) :
    rewardPredictionError r₁ p ≤ rewardPredictionError r₂ p := by
  unfold rewardPredictionError; omega

/-! ## Problem 36: Memory consolidation in sleep

During sleep a new memory is consolidated: its strength
grows and it becomes stable. In this textbook model a
memory starts at 50 units and each sleep cycle adds 10
units of strength, so strength grows with each cycle,
never falls, and after three cycles it reaches 80 units.
-/

/-- Memory strength before sleep, in units. -/
def memoryStrengthStart : Nat := 50

/-- Strength gained per sleep cycle, in units. -/
def consolidationGain : Nat := 10

/-- Memory strength after `n` sleep cycles. -/
def memoryAfterSleep (n : Nat) : Nat :=
  memoryStrengthStart + n * consolidationGain

theorem memoryAfterSleep_eq (n : Nat) :
    memoryAfterSleep n = 50 + 10 * n := by
  unfold memoryAfterSleep memoryStrengthStart consolidationGain; omega

theorem memoryAfterSleep_zero : memoryAfterSleep 0 = 50 := rfl

theorem memoryAfterSleep_one : memoryAfterSleep 1 = 60 := rfl

theorem memoryAfterSleep_three : memoryAfterSleep 3 = 80 := rfl

theorem memoryAfterSleep_step (n : Nat) :
    memoryAfterSleep (n + 1) = memoryAfterSleep n + 10 := by
  unfold memoryAfterSleep memoryStrengthStart consolidationGain; omega

/-- Each sleep cycle strictly strengthens the memory. -/
theorem consolidation_grows (n : Nat) :
    memoryAfterSleep n < memoryAfterSleep (n + 1) := by
  rw [memoryAfterSleep_step]; omega

/-- Memory strength is monotone in the number of cycles. -/
theorem memoryAfterSleep_mono (a b : Nat) (h : a ≤ b) :
    memoryAfterSleep a ≤ memoryAfterSleep b := by
  unfold memoryAfterSleep memoryStrengthStart consolidationGain; omega

/-- After any positive number of cycles the memory is
    stronger than at the start. -/
theorem memoryAfterSleep_gt_start (n : Nat) (h : 0 < n) :
    memoryStrengthStart < memoryAfterSleep n := by
  unfold memoryAfterSleep memoryStrengthStart consolidationGain; omega

/-- Consolidation never weakens the memory: the strength
    after sleep is at least the starting strength. -/
theorem memoryAfterSleep_ge_start (n : Nat) :
    memoryStrengthStart ≤ memoryAfterSleep n := by
  unfold memoryAfterSleep memoryStrengthStart consolidationGain; omega

/-! ## Problem 37: Cortical layer input order

Thalamic input to the cortex arrives first at layer 4,
the input layer. From there the signal passes to layer 3,
then to layer 5, and then to layer 6. The layers are
reached in that fixed order, so layer 4 is reached first
and layer 6 last. In this textbook model each stage adds
1 time unit, so the whole path takes 4 time units.
-/

/-- Stage index of layer 4, the cortical input layer. -/
def layerFourStage : Nat := 0

/-- Stage index of layer 3 in the input order. -/
def layerThreeStage : Nat := 1

/-- Stage index of layer 5 in the input order. -/
def layerFiveStage : Nat := 2

/-- Stage index of layer 6 in the input order. -/
def layerSixStage : Nat := 3

/-- Number of stages in the cortical input path. -/
def corticalStageCount : Nat := 4

/-- Arrival time at a stage, for a signal entering the
    cortex at time `t`, with 1 time unit per stage. -/
def corticalArrival (t stage : Nat) : Nat := t + stage

theorem layerFourStage_eq : layerFourStage = 0 := rfl

theorem layerSixStage_eq : layerSixStage = 3 := rfl

theorem corticalStageCount_eq : corticalStageCount = 4 := rfl

/-- The layers are reached in input order: layer 4 first,
    then layer 3, then layer 5, then layer 6. -/
theorem cortical_layer_input_order :
    layerFourStage < layerThreeStage ∧ layerThreeStage < layerFiveStage ∧
    layerFiveStage < layerSixStage := by
  unfold layerFourStage layerThreeStage layerFiveStage layerSixStage
  constructor
  · omega
  · constructor <;> omega

/-- Layer 4 is the first layer reached: its stage is 0. -/
theorem input_layer_is_first : layerFourStage = 0 := rfl

/-- Layer 6 is the last layer reached. -/
theorem output_layer_is_last :
    layerSixStage + 1 = corticalStageCount := rfl

theorem corticalArrival_eq (t s : Nat) : corticalArrival t s = t + s := rfl

/-- Layer 4 is reached before layer 6 from the same start. -/
theorem layer_four_before_layer_six (t : Nat) :
    corticalArrival t layerFourStage < corticalArrival t layerSixStage := by
  unfold corticalArrival layerFourStage layerSixStage; omega

/-- A later stage is never reached earlier. -/
theorem corticalArrival_mono (t s₁ s₂ : Nat) (h : s₁ ≤ s₂) :
    corticalArrival t s₁ ≤ corticalArrival t s₂ := by
  unfold corticalArrival; omega

/-- The last stage is reached strictly after the input arrives. -/
theorem corticalArrival_last_after (t : Nat) :
    t < corticalArrival t layerSixStage := by
  unfold corticalArrival layerSixStage; omega

/-! ## Problem 38: Hippocampal place cell map

Hippocampal place cells each fire when the animal is in
one small region of its environment, the cell's place
field. Together the fields tile the environment, so each
location falls in exactly one field and the active cell
gives a map of position. In this textbook model each
field is 10 units wide: field `cell` starts at
`cell * 10`, and its centre, where the cell fires most
strongly, is 5 units later.
-/

/-- Width of one place field, in position units. -/
def placeFieldWidth : Nat := 10

/-- Start position of the place field of cell `cell`. -/
def placeFieldStart (cell : Nat) : Nat := cell * 10

/-- Centre of the place field of cell `cell`, where the
    cell fires most strongly. -/
def placeCellCentre (cell : Nat) : Nat := cell * 10 + 5

/-- A position is in a cell's place field when it lies
    from the field start up to, but not including, the
    next field start. -/
def inPlaceField (cell pos : Nat) : Prop :=
  placeFieldStart cell ≤ pos ∧ pos < placeFieldStart cell + 10

theorem placeFieldWidth_eq : placeFieldWidth = 10 := rfl

theorem placeFieldStart_zero : placeFieldStart 0 = 0 := rfl

theorem placeFieldStart_one : placeFieldStart 1 = 10 := rfl

theorem placeCellCentre_zero : placeCellCentre 0 = 5 := rfl

theorem placeCellCentre_one : placeCellCentre 1 = 15 := rfl

theorem placeCellCentre_two : placeCellCentre 2 = 25 := rfl

theorem placeFieldStart_eq (cell : Nat) :
    placeFieldStart cell = cell * placeFieldWidth := rfl

/-- Field starts grow with the cell index: a later cell
    covers a later part of the environment. -/
theorem placeFieldStart_mono (a b : Nat) (h : a ≤ b) :
    placeFieldStart a ≤ placeFieldStart b := by
  unfold placeFieldStart; omega

/-- Centres grow with the cell index, strictly. -/
theorem placeCellCentre_strictMono (a b : Nat) (h : a < b) :
    placeCellCentre a < placeCellCentre b := by
  unfold placeCellCentre; omega

/-- A cell's centre lies inside its own place field. -/
theorem placeCellCentre_in_field (cell : Nat) :
    inPlaceField cell (placeCellCentre cell) := by
  unfold inPlaceField placeFieldStart placeCellCentre
  constructor <;> omega

/-- The first field holds exactly the positions below 10. -/
theorem inPlaceField_zero_iff (pos : Nat) :
    inPlaceField 0 pos ↔ pos < 10 := by
  unfold inPlaceField placeFieldStart
  constructor
  · intro h
    have h₂ := h.2
    omega
  · intro h
    constructor <;> omega

/-- The centre of the next field is one field width
    after the centre of this field. -/
theorem placeCellCentre_step (cell : Nat) :
    placeCellCentre (cell + 1) = placeCellCentre cell + 10 := by
  unfold placeCellCentre; omega

/-- A position at a field start is in that field. -/
theorem placeFieldStart_in_field (cell : Nat) :
    inPlaceField cell (placeFieldStart cell) := by
  unfold inPlaceField
  constructor <;> omega

/-! ## Problem 39: Brain wave band order

Brain waves are sorted into bands by frequency, slowest
to fastest: delta (up to 4 Hz), theta (up to 8 Hz),
alpha (up to 13 Hz), and beta (up to 30 Hz), with gamma
above beta. The bands keep this fixed order, so a faster
band always has a higher rank and a higher upper
frequency than a slower band.
-/

/-- Rank of the delta band, the slowest band. -/
def deltaBandRank : Nat := 0

/-- Rank of the theta band. -/
def thetaBandRank : Nat := 1

/-- Rank of the alpha band in the band order. -/
def alphaBandRank : Nat := 2

/-- Rank of the beta band. -/
def betaBandRank : Nat := 3

/-- Rank of the gamma band, the fastest band. -/
def gammaBandRank : Nat := 4

/-- Upper frequency of the delta band, in hertz. -/
def deltaUpperHz : Nat := 4

/-- Upper frequency of the theta band, in hertz. -/
def thetaUpperHz : Nat := 8

/-- Upper frequency of the alpha band, in hertz. -/
def alphaUpperHz : Nat := 13

/-- Upper frequency of the beta band, in hertz. -/
def betaUpperHz : Nat := 30

/-- A frequency lies in the alpha range when it is
    above the theta upper bound and at most the alpha
    upper bound. -/
def inAlphaRange (freq : Nat) : Prop :=
  thetaUpperHz < freq ∧ freq ≤ alphaUpperHz

theorem deltaUpperHz_eq : deltaUpperHz = 4 := rfl

theorem alphaUpperHz_eq : alphaUpperHz = 13 := rfl

theorem betaUpperHz_eq : betaUpperHz = 30 := rfl

/-- The bands keep their order: delta, then theta, then
    alpha, then beta, then gamma. -/
theorem brain_wave_band_order :
    deltaBandRank < thetaBandRank ∧ thetaBandRank < alphaBandRank ∧
    alphaBandRank < betaBandRank ∧ betaBandRank < gammaBandRank := by
  unfold deltaBandRank thetaBandRank alphaBandRank betaBandRank gammaBandRank
  constructor
  · omega
  · constructor
    · omega
    · constructor <;> omega

/-- Delta is the slowest band: its rank is 0. -/
theorem delta_is_slowest : deltaBandRank = 0 := rfl

/-- Gamma is the fastest band: it ranks after beta. -/
theorem gamma_is_fastest : betaBandRank < gammaBandRank := by
  unfold betaBandRank gammaBandRank; omega

/-- The upper frequencies grow in the same order as
    the bands: delta, then theta, then alpha, then beta. -/
theorem wave_freq_order :
    deltaUpperHz < thetaUpperHz ∧ thetaUpperHz < alphaUpperHz ∧
    alphaUpperHz < betaUpperHz := by
  unfold deltaUpperHz thetaUpperHz alphaUpperHz betaUpperHz
  constructor
  · omega
  · constructor <;> omega

/-- Ten hertz lies in the alpha range. -/
theorem inAlphaRange_ten : inAlphaRange 10 := by
  unfold inAlphaRange thetaUpperHz alphaUpperHz
  constructor <;> omega

/-- The alpha range is exactly the frequencies above
    8 hertz and at most 13 hertz. -/
theorem inAlphaRange_iff (freq : Nat) :
    inAlphaRange freq ↔ 8 < freq ∧ freq ≤ 13 := by
  unfold inAlphaRange thetaUpperHz alphaUpperHz
  constructor
  · intro h
    have h₁ := h.1
    have h₂ := h.2
    constructor <;> omega
  · intro h
    have h₁ := h.1
    have h₂ := h.2
    constructor <;> omega

/-- Four hertz is not in the alpha range: it is a
    delta frequency. -/
theorem not_inAlphaRange_four : ¬ inAlphaRange 4 := by
  unfold inAlphaRange thetaUpperHz
  intro h
  have h₁ := h.1
  omega

/-! ## Problem 40: Sleep stage cycle order

Sleep runs in cycles through a fixed stage order: wake,
then light sleep (stage N1), then stage N2, then deep
sleep (stage N3), then rapid eye movement sleep (REM).
After REM the cycle starts again at wake. In this
textbook model one full cycle takes about 90 minutes,
and the stages are always visited in this order.
-/

/-- Stage index of wake in the sleep cycle. -/
def wakeSleepStage : Nat := 0

/-- Stage index of light sleep, stage N1. -/
def n1SleepStage : Nat := 1

/-- Stage index of stage N2. -/
def n2SleepStage : Nat := 2

/-- Stage index of deep sleep, stage N3. -/
def n3SleepStage : Nat := 3

/-- Stage index of REM sleep, the last stage. -/
def remSleepStage : Nat := 4

/-- Number of stages in one sleep cycle. -/
def sleepCycleStages : Nat := 5

/-- Length of one sleep cycle, in minutes. -/
def sleepCycleMinutes : Nat := 90

/-- The stage after stage `s` in the cycle: the next
    stage, or wake again after REM. -/
def nextSleepStage (s : Nat) : Nat :=
  if s < 4 then s + 1 else 0

/-- Total sleep time after `n` full cycles, in minutes. -/
def totalSleepMinutes (cycles : Nat) : Nat :=
  cycles * sleepCycleMinutes

theorem wakeSleepStage_eq : wakeSleepStage = 0 := rfl

theorem remSleepStage_eq : remSleepStage = 4 := rfl

theorem sleepCycleMinutes_eq : sleepCycleMinutes = 90 := rfl

theorem totalSleepMinutes_three : totalSleepMinutes 3 = 270 := rfl

/-- The stages are visited in cycle order: wake, then
    N1, then N2, then N3, then REM. -/
theorem sleep_stage_cycle_order :
    wakeSleepStage < n1SleepStage ∧ n1SleepStage < n2SleepStage ∧
    n2SleepStage < n3SleepStage ∧ n3SleepStage < remSleepStage := by
  unfold wakeSleepStage n1SleepStage n2SleepStage n3SleepStage remSleepStage
  constructor
  · omega
  · constructor
    · omega
    · constructor <;> omega

/-- Wake is the first stage of the cycle. -/
theorem wake_is_first : wakeSleepStage = 0 := rfl

/-- REM is the last stage: one step after it the
    cycle count is complete. -/
theorem rem_is_last : remSleepStage + 1 = sleepCycleStages := rfl

/-- Before REM, the next stage is the following stage. -/
theorem nextSleepStage_of_lt (s : Nat) (h : s < 4) :
    nextSleepStage s = s + 1 := by
  unfold nextSleepStage
  split <;> omega

theorem nextSleepStage_wake : nextSleepStage wakeSleepStage = n1SleepStage := by
  decide

/-- After REM the cycle starts again at wake. -/
theorem nextSleepStage_rem : nextSleepStage remSleepStage = wakeSleepStage := by
  decide

/-- Total sleep time grows with the number of cycles. -/
theorem totalSleepMinutes_mono (a b : Nat) (h : a ≤ b) :
    totalSleepMinutes a ≤ totalSleepMinutes b := by
  unfold totalSleepMinutes sleepCycleMinutes; omega

/-- Each extra cycle adds 90 minutes of sleep. -/
theorem totalSleepMinutes_step (n : Nat) :
    totalSleepMinutes (n + 1) = totalSleepMinutes n + 90 := by
  unfold totalSleepMinutes sleepCycleMinutes; omega

/-! ## Problem 41: Connectivity hub degree

In a brain connectivity network, a node's degree is its
number of connections. A hub is a node with an unusually
high degree: in this textbook model a node counts as a
hub when its degree is at least 10. A typical node has
degree 4, while a hub node here has degree 25, so the
hub holds far more connections than a typical node, and
adding connections can never take hub status away.
-/

/-- Degree at or above which a node counts as a hub. -/
def hubThreshold : Nat := 10

/-- Degree of the hub node in this model network. -/
def hubNodeDegree : Nat := 25

/-- Degree of a typical node in this model network. -/
def typicalNodeDegree : Nat := 4

/-- A node with the given degree is a hub when its
    degree reaches the hub threshold. -/
def isHub (degree : Nat) : Prop := hubThreshold ≤ degree

/-- Degree of a node after `added` new connections
    are added to a node of degree `degree`. -/
def degreeAfterAdding (degree added : Nat) : Nat := degree + added

theorem hubThreshold_eq : hubThreshold = 10 := rfl

theorem hubNodeDegree_eq : hubNodeDegree = 25 := rfl

theorem typicalNodeDegree_eq : typicalNodeDegree = 4 := rfl

theorem degreeAfterAdding_eq (d a : Nat) :
    degreeAfterAdding d a = d + a := rfl

/-- The hub node holds more connections than a
    typical node. -/
theorem hub_degree_gt_typical : typicalNodeDegree < hubNodeDegree := by
  unfold typicalNodeDegree hubNodeDegree; omega

/-- The hub node is a hub. -/
theorem hubNode_isHub : isHub hubNodeDegree := by
  unfold isHub hubNodeDegree hubThreshold; omega

/-- A typical node is not a hub. -/
theorem typicalNode_not_hub : ¬ isHub typicalNodeDegree := by
  unfold isHub typicalNodeDegree hubThreshold
  omega

/-- A node is a hub exactly when its degree is at
    least 10. -/
theorem isHub_iff (degree : Nat) : isHub degree ↔ 10 ≤ degree := by
  unfold isHub hubThreshold
  constructor <;> intro h <;> omega

/-- Hub status is monotone: a node with a degree at
    least that of a hub is also a hub. -/
theorem isHub_mono (d e : Nat) (h : d ≤ e) (hd : isHub d) : isHub e := by
  unfold isHub hubThreshold at *
  omega

/-- Adding connections to a hub keeps it a hub. -/
theorem isHub_after_adding (d a : Nat) (hd : isHub d) :
    isHub (degreeAfterAdding d a) := by
  unfold degreeAfterAdding
  exact isHub_mono d (d + a) (by omega) hd

/-- A node of degree 10 is a hub, and a node of
    degree 9 is not. -/
theorem isHub_ten : isHub 10 := by
  unfold isHub hubThreshold; omega

theorem not_isHub_nine : ¬ isHub 9 := by
  unfold isHub hubThreshold; omega

/-! ## Problem 42: Lesion and deficit mapping

Damage to one brain area takes away the function that
area carries, and leaves the functions of other areas in
place. In this textbook model four areas carry four
different functions, coded 1 to 4: Broca's area carries
speech production, Wernicke's area carries language
comprehension, the motor cortex carries movement, and
the visual cortex carries vision. A lesion of an area
sets its own function to zero. A larger lesion also
gives a deficit at least as severe as a smaller one.
-/

/-- The four brain areas in this lesion model. -/
inductive BrainArea where
  | broca
  | wernicke
  | motorCortex
  | visualCortex
  deriving DecidableEq, Repr

/-- Function code carried by each area: speech production
    is 1, comprehension is 2, movement is 3, vision is 4. -/
def areaFunctionCode : BrainArea → Nat
  | .broca => 1
  | .wernicke => 2
  | .motorCortex => 3
  | .visualCortex => 4

/-- Function left in an area after a lesion: zero in the
    lesioned area itself, and the area's own function
    everywhere else. -/
def functionAfterLesion (lesioned area : BrainArea) : Nat :=
  if lesioned = area then 0 else areaFunctionCode area

/-- Severity of a deficit for a lesion of the given
    extent, in percent of the area damaged. -/
def deficitSeverity (lesionExtent : Nat) : Nat := lesionExtent

theorem areaFunctionCode_broca : areaFunctionCode .broca = 1 := rfl

theorem areaFunctionCode_visual : areaFunctionCode .visualCortex = 4 := rfl

/-- A lesion takes away the function of its own area. -/
theorem lesion_loses_own_function (a : BrainArea) :
    functionAfterLesion a a = 0 := by
  simp [functionAfterLesion]

theorem broca_lesion_loses_speech :
    functionAfterLesion .broca .broca = 0 := by
  decide

/-- A lesion in one area spares the function of another. -/
theorem broca_lesion_spares_vision :
    functionAfterLesion .broca .visualCortex = 4 := by
  decide

theorem motor_lesion_spares_speech :
    functionAfterLesion .motorCortex .broca = 1 := by
  decide

/-- Different areas carry different functions. -/
theorem broca_function_ne_motor :
    areaFunctionCode .broca ≠ areaFunctionCode .motorCortex := by
  decide

/-- A larger lesion gives a deficit at least as severe. -/
theorem deficitSeverity_mono (a b : Nat) (h : a ≤ b) :
    deficitSeverity a ≤ deficitSeverity b := by
  unfold deficitSeverity; omega

theorem deficitSeverity_zero : deficitSeverity 0 = 0 := rfl

/-! ## Problem 43: Development pruning curve

Early in development the brain makes more synapses than
it keeps. After the childhood peak, synapses are pruned:
the count falls steadily and never rises again. In this
textbook model the count at the peak is 100 units, and
pruning removes 5 units per year, so the count is 50
units after ten years and reaches zero after twenty.
-/

/-- Synapse count at a given age in the pruning model:
    100 units at the peak, minus 5 units per year. -/
def synapseCountAt (age : Nat) : Nat := 100 - 5 * age

/-- Synapse count at the childhood peak. -/
def peakSynapseCount : Nat := 100

theorem synapseCountAt_eq (age : Nat) :
    synapseCountAt age = 100 - 5 * age := rfl

/-- The count starts at the childhood peak. -/
theorem synapseCountAt_zero : synapseCountAt 0 = peakSynapseCount := rfl

theorem synapseCountAt_ten : synapseCountAt 10 = 50 := rfl

theorem synapseCountAt_twenty : synapseCountAt 20 = 0 := rfl

/-- Pruning never raises the count: a later age has a
    count no larger than an earlier age. -/
theorem synapseCountAt_antitone (a b : Nat) (h : a ≤ b) :
    synapseCountAt b ≤ synapseCountAt a := by
  unfold synapseCountAt; omega

/-- The count never exceeds the childhood peak. -/
theorem synapseCountAt_le_peak (age : Nat) :
    synapseCountAt age ≤ peakSynapseCount := by
  unfold synapseCountAt peakSynapseCount; omega

/-- The adult count after ten years is below the peak. -/
theorem pruning_lowers_count : synapseCountAt 10 < synapseCountAt 0 := by
  unfold synapseCountAt; omega

/-- One more year of pruning never raises the count. -/
theorem synapseCountAt_step_not_increase (age : Nat) :
    synapseCountAt (age + 1) ≤ synapseCountAt age := by
  unfold synapseCountAt; omega

/-! ## Problem 44: Spike sorting cluster count

Spikes recorded from one electrode come from several
nearby neurons. Spike sorting groups the spikes by
waveform shape: each distinct waveform shape forms one
cluster, and each cluster stands for one neuron. In this
textbook model a recording holds 120 spikes sorted into
4 clusters, so each cluster holds 30 spikes, and the
number of clusters never exceeds the number of spikes
when every cluster holds at least one spike.
-/

/-- Number of clusters found in this model recording. -/
def sortedClusterCount : Nat := 4

/-- Total spikes in this model recording. -/
def totalSortedSpikes : Nat := 120

/-- Number of clusters for a given number of distinct
    waveform shapes: one cluster per shape. -/
def clusterCountFor (waveformShapes : Nat) : Nat := waveformShapes

/-- Spikes in each cluster when `total` spikes are
    shared evenly over `clusters` clusters. -/
def spikesPerCluster (total clusters : Nat) : Nat := total / clusters

theorem sortedClusterCount_eq : sortedClusterCount = 4 := rfl

theorem clusterCountFor_eq (n : Nat) : clusterCountFor n = n := rfl

theorem clusterCountFor_four : clusterCountFor 4 = sortedClusterCount := rfl

/-- The model recording sorts evenly: 30 spikes per cluster. -/
theorem spikesPerCluster_model :
    spikesPerCluster totalSortedSpikes sortedClusterCount = 30 := rfl

theorem spikesPerCluster_zero_spikes (c : Nat) :
    spikesPerCluster 0 c = 0 := by
  unfold spikesPerCluster; exact Nat.zero_div c

/-- More distinct waveform shapes give at least as
    many clusters. -/
theorem clusterCountFor_mono (a b : Nat) (h : a ≤ b) :
    clusterCountFor a ≤ clusterCountFor b := by
  unfold clusterCountFor; omega

/-- The clusters found never exceed the spikes recorded,
    in a sorting where the cluster count is no larger
    than the spike count to start with. -/
theorem clusterCount_le_spikes (shapes spikes : Nat) (h : shapes ≤ spikes) :
    clusterCountFor shapes ≤ spikes := by
  unfold clusterCountFor; omega

/-- The spikes counted per cluster, times the clusters,
    do not exceed the total spikes. -/
theorem spikesPerCluster_fits (total clusters : Nat) :
    spikesPerCluster total clusters * clusters ≤ total := by
  unfold spikesPerCluster
  exact Nat.div_mul_le_self total clusters

/-! ## Problem 45: EEG source mixing problem

An EEG electrode does not record one brain source alone:
its signal is a mix of the sources underneath it. With
two electrodes the mixes differ, and the difference of
the two mixes recovers the second source exactly. In
this textbook model the first electrode adds the two
sources, the second adds the first source to twice the
second, and both mixes grow when either source grows.
-/

/-- First electrode mix of two sources: the plain sum. -/
def eegMix1 (sourceA sourceB : Nat) : Nat := sourceA + sourceB

/-- Second electrode mix of two sources: the first
    source plus twice the second source. -/
def eegMix2 (sourceA sourceB : Nat) : Nat := sourceA + 2 * sourceB

theorem eegMix1_eq (a b : Nat) : eegMix1 a b = a + b := rfl

theorem eegMix2_eq (a b : Nat) : eegMix2 a b = a + 2 * b := rfl

theorem eegMix1_example : eegMix1 10 5 = 15 := rfl

theorem eegMix2_example : eegMix2 10 5 = 20 := rfl

/-- Silent sources give a silent electrode. -/
theorem eegMix_zero : eegMix1 0 0 = 0 ∧ eegMix2 0 0 = 0 := by
  constructor <;> rfl

/-- The second mix is never below the first mix. -/
theorem eegMix2_ge_mix1 (a b : Nat) : eegMix1 a b ≤ eegMix2 a b := by
  unfold eegMix1 eegMix2; omega

/-- Unmixing: the difference of the two electrode mixes
    recovers the second source exactly. -/
theorem eeg_unmix_second (a b : Nat) : eegMix2 a b - eegMix1 a b = b := by
  unfold eegMix1 eegMix2; omega

/-- Unmixing: the first mix minus the recovered second
    source gives the first source. -/
theorem eeg_unmix_first (a b : Nat) : eegMix1 a b - b = a := by
  unfold eegMix1; omega

/-- Each electrode mix grows when a source grows. -/
theorem eegMix1_mono_first (a₁ a₂ b : Nat) (h : a₁ ≤ a₂) :
    eegMix1 a₁ b ≤ eegMix1 a₂ b := by
  unfold eegMix1; omega

theorem eegMix2_mono_second (a b₁ b₂ : Nat) (h : b₁ ≤ b₂) :
    eegMix2 a b₁ ≤ eegMix2 a b₂ := by
  unfold eegMix2; omega

/-! ## Problem 46: fMRI blood signal lag

Functional MRI does not measure neural activity directly:
it measures the blood oxygen signal (BOLD), which follows
the neural activity with a lag. In this textbook model the
blood signal peaks 6 seconds after the neural event, so
the peak time is the event time plus 6 seconds, and the
lag is the same whatever time the event happens.
-/

/-- Lag of the blood signal behind neural activity,
    in seconds. -/
def fmriLagSeconds : Nat := 6

/-- Time of the blood signal peak for a neural event
    at time `t`, in seconds. -/
def boldPeakTime (t : Nat) : Nat := t + fmriLagSeconds

/-- Strength of the blood signal at its peak, in scaled
    units, for a neural event of the given strength. -/
def boldPeakSignal (strength : Nat) : Nat := 2 * strength

theorem fmriLagSeconds_eq : fmriLagSeconds = 6 := rfl

theorem boldPeakTime_eq (t : Nat) : boldPeakTime t = t + 6 := rfl

theorem boldPeakTime_ten : boldPeakTime 10 = 16 := rfl

/-- The blood signal peak is strictly after the neural event. -/
theorem boldPeak_after_event (t : Nat) : t < boldPeakTime t := by
  unfold boldPeakTime fmriLagSeconds; omega

/-- The lag is always exactly 6 seconds, at any event time. -/
theorem boldPeak_lag_constant (t : Nat) :
    boldPeakTime t - t = fmriLagSeconds := by
  unfold boldPeakTime fmriLagSeconds; omega

/-- A later neural event gives a later blood signal peak. -/
theorem boldPeakTime_mono (a b : Nat) (h : a ≤ b) :
    boldPeakTime a ≤ boldPeakTime b := by
  unfold boldPeakTime; omega

/-- A stronger neural event gives a stronger peak signal. -/
theorem boldPeakSignal_mono (a b : Nat) (h : a ≤ b) :
    boldPeakSignal a ≤ boldPeakSignal b := by
  unfold boldPeakSignal; omega

theorem boldPeakSignal_ten : boldPeakSignal 10 = 20 := rfl

/-! ## Problem 47: Calcium imaging decay kernel

In calcium imaging a fluorescent indicator lights up when
calcium enters the cell, and the fluorescence then decays
away as the calcium is cleared. In this textbook model the
signal starts at 64 units after an event and halves at
each decay step, giving 32, 16, 8, and so on. The signal
never rises during the decay and never exceeds its start.
-/

/-- Calcium fluorescence signal after `n` decay steps,
    starting from 64 units and halving each step. -/
def calciumSignal : Nat → Nat
  | 0 => 64
  | n + 1 => calciumSignal n / 2

theorem calciumSignal_zero : calciumSignal 0 = 64 := rfl

theorem calciumSignal_one : calciumSignal 1 = 32 := rfl

theorem calciumSignal_two : calciumSignal 2 = 16 := rfl

theorem calciumSignal_three : calciumSignal 3 = 8 := rfl

/-- Each decay step never raises the signal. -/
theorem calcium_step_not_increase (n : Nat) :
    calciumSignal (n + 1) ≤ calciumSignal n := by
  show calciumSignal n / 2 ≤ calciumSignal n
  exact Nat.div_le_self _ _

/-- The decay strictly lowers the signal at the first step. -/
theorem calcium_decays : calciumSignal 1 < calciumSignal 0 := by
  decide

/-- The signal never exceeds its starting value. -/
theorem calciumSignal_le_start (n : Nat) : calciumSignal n ≤ 64 := by
  induction n with
  | zero => exact Nat.le_refl 64
  | succ k ih =>
    calc calciumSignal (k + 1) ≤ calciumSignal k :=
          calcium_step_not_increase k
      _ ≤ 64 := ih

/-- After three decay steps the signal is at most one
    eighth of its start: 8 is 64 divided by 8. -/
theorem calciumSignal_three_le : calciumSignal 3 * 8 = 64 := rfl

/-! ## Problem 48: Seizure spread pattern

A seizure starts at one focus region and spreads to
neighbouring regions step by step. In this textbook model
one new region is involved at each spread step, so after
`n` steps `n + 1` regions are involved (the focus plus the
`n` regions reached), and a region at spread distance `d`
from the focus is first reached at step `d`.
-/

/-- Number of regions involved after `n` spread steps:
    the focus region plus one new region per step. -/
def seizureRegionsInvolved (n : Nat) : Nat := n + 1

/-- First step at which a region at spread distance `d`
    from the focus is reached. -/
def seizureReachStep (d : Nat) : Nat := d

theorem seizureRegionsInvolved_zero : seizureRegionsInvolved 0 = 1 := rfl

theorem seizureRegionsInvolved_three : seizureRegionsInvolved 3 = 4 := rfl

theorem seizureReachStep_eq (d : Nat) : seizureReachStep d = d := rfl

/-- Each spread step involves exactly one more region. -/
theorem seizure_spread_step (n : Nat) :
    seizureRegionsInvolved (n + 1) = seizureRegionsInvolved n + 1 := by
  unfold seizureRegionsInvolved; omega

/-- The seizure strictly grows at every spread step. -/
theorem seizure_spreads (n : Nat) :
    seizureRegionsInvolved n < seizureRegionsInvolved (n + 1) := by
  rw [seizure_spread_step]; omega

/-- More spread steps never involve fewer regions. -/
theorem seizureRegionsInvolved_mono (a b : Nat) (h : a ≤ b) :
    seizureRegionsInvolved a ≤ seizureRegionsInvolved b := by
  unfold seizureRegionsInvolved; omega

/-- A farther region is reached no earlier than a nearer one. -/
theorem seizureReachStep_mono (a b : Nat) (h : a ≤ b) :
    seizureReachStep a ≤ seizureReachStep b := by
  unfold seizureReachStep; omega

/-- A region at distance 4 is reached after a region at
    distance 1: the spread moves outward in order. -/
theorem seizure_spread_outward :
    seizureReachStep 1 < seizureReachStep 4 := by
  unfold seizureReachStep; omega

/-! ## Problem 49: Dopamine loss in a Parkinson model

In Parkinson's disease the dopamine producing cells of the
substantia nigra die off, and the dopamine level falls
steadily. In this textbook model the level starts at 100
units and falls by 10 units per year, reaching half its
start after five years and zero after ten. Motor symptoms
appear once the level drops below the symptom threshold
of 50 units.
-/

/-- Dopamine level after `years` years of loss: 100 units
    at the start, minus 10 units per year. -/
def dopamineLevelAt (years : Nat) : Nat := 100 - 10 * years

/-- Total dopamine lost after `years` years. -/
def dopamineLoss (years : Nat) : Nat := 10 * years

/-- Dopamine level below which motor symptoms appear. -/
def dopamineSymptomThreshold : Nat := 50

theorem dopamineLevelAt_eq (y : Nat) :
    dopamineLevelAt y = 100 - 10 * y := rfl

theorem dopamineLevelAt_zero : dopamineLevelAt 0 = 100 := rfl

theorem dopamineLevelAt_five : dopamineLevelAt 5 = 50 := rfl

theorem dopamineLevelAt_ten : dopamineLevelAt 10 = 0 := rfl

theorem dopamineSymptomThreshold_eq : dopamineSymptomThreshold = 50 := rfl

/-- The dopamine level never rises: a later year has a
    level no larger than an earlier year. -/
theorem dopamineLevelAt_antitone (a b : Nat) (h : a ≤ b) :
    dopamineLevelAt b ≤ dopamineLevelAt a := by
  unfold dopamineLevelAt; omega

/-- The level never exceeds its starting value. -/
theorem dopamineLevelAt_le_start (y : Nat) : dopamineLevelAt y ≤ 100 := by
  unfold dopamineLevelAt; omega

/-- After six years the level is below the symptom threshold. -/
theorem dopamine_below_threshold_at_six :
    dopamineLevelAt 6 < dopamineSymptomThreshold := by
  unfold dopamineLevelAt dopamineSymptomThreshold; omega

/-- In any year past the fifth, the level is below the
    symptom threshold. -/
theorem dopamine_below_threshold_of_gt (y : Nat) (h : 5 < y) :
    dopamineLevelAt y < dopamineSymptomThreshold := by
  unfold dopamineLevelAt dopamineSymptomThreshold; omega

/-- The total loss grows with the years of disease. -/
theorem dopamineLoss_mono (a b : Nat) (h : a ≤ b) :
    dopamineLoss a ≤ dopamineLoss b := by
  unfold dopamineLoss; omega

theorem dopamineLoss_five : dopamineLoss 5 = 50 := rfl

/-! ## Problem 50: Amyloid cascade steps

The amyloid cascade runs in a fixed order of steps: first
the amyloid precursor protein is cut, then amyloid beta is
produced, then plaques form, then tau tangles appear, and
finally neurons die. In this textbook model the five steps
are numbered 1 to 5 in that order, each step comes after
the one before it, and the next step after any step but
the last is the following step number.
-/

/-- Step number of the precursor protein cut. -/
def appCleavageStep : Nat := 1

/-- Step number of amyloid beta production. -/
def abetaProductionStep : Nat := 2

/-- Step number of plaque formation. -/
def plaqueFormationStep : Nat := 3

/-- Step number of tau tangle formation. -/
def tauTangleStep : Nat := 4

/-- Step number of neuron death, the last cascade step. -/
def neuronDeathStep : Nat := 5

/-- Total number of steps in the cascade. -/
def amyloidCascadeSteps : Nat := 5

/-- The next cascade step after step `s`: the following
    step, staying at the last step once it is reached. -/
def nextCascadeStep (s : Nat) : Nat :=
  if s < amyloidCascadeSteps then s + 1 else s

theorem appCleavageStep_eq : appCleavageStep = 1 := rfl

theorem neuronDeathStep_eq : neuronDeathStep = 5 := rfl

theorem amyloidCascadeSteps_eq : amyloidCascadeSteps = 5 := rfl

/-- The cascade steps run in their fixed order: each step
    comes strictly before the next one. -/
theorem amyloid_cascade_order :
    appCleavageStep < abetaProductionStep ∧
    abetaProductionStep < plaqueFormationStep ∧
    plaqueFormationStep < tauTangleStep ∧
    tauTangleStep < neuronDeathStep := by
  unfold appCleavageStep abetaProductionStep plaqueFormationStep
    tauTangleStep neuronDeathStep
  constructor
  · omega
  · constructor
    · omega
    · constructor <;> omega

/-- The last step of the cascade is neuron death. -/
theorem neuronDeath_is_last : neuronDeathStep = amyloidCascadeSteps := rfl

/-- Before the last step, the next step is the following one. -/
theorem nextCascadeStep_of_lt (s : Nat) (h : s < amyloidCascadeSteps) :
    nextCascadeStep s = s + 1 := by
  unfold nextCascadeStep
  rw [ite_eq_left h]

/-- At the last step the cascade stays at the last step. -/
theorem nextCascadeStep_last :
    nextCascadeStep neuronDeathStep = neuronDeathStep := by
  unfold nextCascadeStep neuronDeathStep amyloidCascadeSteps
  rw [ite_eq_right (by omega : ¬ (5 : Nat) < 5)]

/-- The cascade never goes backwards: the next step is
    never before the current step. -/
theorem nextCascadeStep_ge (s : Nat) : s ≤ nextCascadeStep s := by
  unfold nextCascadeStep
  by_cases h : s < amyloidCascadeSteps
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; exact Nat.le_refl s

/-- Four steps on from the first step reach the last step. -/
theorem cascade_reaches_neuron_death :
    nextCascadeStep (nextCascadeStep (nextCascadeStep
      (nextCascadeStep appCleavageStep))) = neuronDeathStep := by
  decide

end Neuroscience.Core
