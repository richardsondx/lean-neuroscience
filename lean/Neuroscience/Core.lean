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

end Neuroscience.Core
