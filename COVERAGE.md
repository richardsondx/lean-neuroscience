# Coverage, Neuroscience, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-neuroscience.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: neurons, synapses, circuits, coding, plasticity. Watches: medicine for diagnosis and treatment claims.
- Biology owns cell and gene facts. Medicine owns disorders, diagnosis, and treatment. Chemistry owns transmitter molecules.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds analysis, probability, and information tools that this field needs. Physics in Lean holds signal and dynamics parts only as general math. No checked broad neuroscience library was verified in this run. Simulation tools outside Lean exist, and they are not proof libraries.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Neuron and synapse types.
- Membrane potential and current variables.
- Ion channel open and closed states.
- Action potential threshold rule.
- Synaptic weight and update rule types.
- Spike train type and rate definitions.
- Network graph type for circuits.
- Plasticity rule as a checked update function.

## Coverage tree, in dependency order
- Part 1: Neuron types and cell properties.
- Part 2: Membrane potential and ion channels.
- Part 3: Action potentials and propagation.
- Part 4: Synapses and neurotransmitters.
- Part 5: Neural circuits and network models.
- Part 6: Sensory systems: vision, hearing, touch.
- Part 7: Motor systems and control.
- Part 8: Learning, memory, and plasticity.
- Part 9: Brain regions and connectivity.
- Part 10: Neural coding and information measures.
- Part 11: Oscillations and population dynamics.
- Part 12: Development of the nervous system.
- Part 13: Disorder models, owned with medicine.
- Part 14: Measurement methods: spikes, imaging, fields.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-biology, lean-chemistry, Mathlib signal and probability tools.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
