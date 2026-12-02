import Init

/-!
# Neuroscience, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Neuroscience.Floor

inductive ChannelState where
  | open | closed
  deriving DecidableEq, Repr

/-- The other state of an ion channel. -/
def ChannelState.toggle : ChannelState -> ChannelState
  | .open => .closed
  | .closed => .open

theorem toggle_toggle (s : ChannelState) : s.toggle.toggle = s := by
  cases s <;> rfl

/-- A spike train is a list of spike times, in whole steps. -/
abbrev SpikeTrain := List Nat

theorem toggle_open : ChannelState.toggle .open = .closed := rfl

end Neuroscience.Floor
