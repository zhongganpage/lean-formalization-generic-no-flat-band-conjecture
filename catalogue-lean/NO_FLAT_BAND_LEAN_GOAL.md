# Complete the no-flat-band Lean catalogue

Formalize the full periodic divergence-form catalogue in `acoustic-lean`. Continue from the first unchecked proof obligation in the latest verified checkpoint.

## Short-term goal: 75 verified entries

Start from the 33 completed entries in Round 68. Finish 42 additional catalogue IDs and bring the verified total to 75. Prioritize short source claims that follow from existing declarations, followed by entries whose remaining proof is a small reusable lemma or an exact finite verification.

Count a new entry when the Lean declarations cover its established source claims and the pinned build and audit pass. Keep partial proofs, unchecked computations and open mathematical obligations in the backlog with their precise source spans.

## Completion criteria

- Account for all 749 entries in `NO_FLAT_BAND_LEAN_BACKLOG.tsv`, including remarks, examples, quantitative bounds, external inputs, and numerical benchmarks. Link every verified claim to its exact Lean declaration and source span.
- For each established claim, check that the formal theorem preserves the source hypotheses, constants, energy units, endpoint conventions, and order of quantifiers. Identify dependencies on external theorems and certified computations explicitly. Record genuinely open claims with their precise remaining mathematical obligations.
- Integrate the verified declarations into the package and audit. Pass a pinned build and declaration audit with zero errors, warnings, unexpected axioms, and unproved placeholders in the audited declarations. Recheck the runtime fixtures and both immutable catalogue hashes.
- Keep the backlog, plan, and handoff current. Record the exact verification command, audit totals, and outstanding obligations at each checkpoint.

At the verified Round 84 checkpoint, 75 of 75 entries are complete and 0 remain. The [handoff](NO_FLAT_BAND_LEAN_HANDOFF.md) records the new proof scopes and outstanding prerequisites.

## Current work

Classes 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 56, 59, and 60 are complete at their stated scope. Class 49 records scoped energy exclusions and failure of the raw sign comparison, with the separate all-energy benchmark tracked under C065. Class 50 reaches the exact closed endpoint 779π²/200 for the literal tensor. Class 51 proves the entire closed disconnected interval at the stated single real side phase. The Class 52 window theorem reduces to the fourteen literal finite endpoint certificates. Classes 59 and 60 include their source comparisons. 28 of 28 literal endpoint checks passed in compiled Lean, with both endpoints checked in rows 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14. The literal Class 52 kernel replays remain tracked in the catalogue. Class 69 is complete, including the exact physical transport at the prescribed complex phase. Round 68 records 33 complete entries out of 749. Class 62 now has both literal energy cutoffs and complex inverses in the ordinary kernel. The remaining Class 62 proof concerns witness generation. Class 63 now links the first 12 pivots of lower panel 1 to the exact replay.

See [handoff](NO_FLAT_BAND_LEAN_HANDOFF.md), [backlog](NO_FLAT_BAND_LEAN_BACKLOG.tsv), and [verification plan](NO_FLAT_BAND_LEAN_PLAN.md).
