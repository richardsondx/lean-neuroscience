import Init

/-!
# Neuroscience, core

Textbook rules for the first gap problems, in Lean core only.
Every proof in this file is complete.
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

end Neuroscience.Core
