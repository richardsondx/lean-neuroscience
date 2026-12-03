import Init

/-!
# Neuroscience, core

Textbook rules for the first gap problems, in Lean core only.
Every proof in this file is complete.

22. Balance of excitation and inhibition
23. Retina centre-surround response
24. Tonotopic map in hearing
25. Touch receptor density map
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

end Neuroscience.Core
