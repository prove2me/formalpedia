-- Prove2me | Theorems.hex_f4.hex_f4.Thm_InputArrangementToy_collisionConstraintOnOriginNotExistence
-- name    : InputArrangementToy.collisionConstraintOnOriginNotExistence
-- status  : Proved
-- author  : @zangetsu
-- created : 2026-12-18T01:39:43.460487+00:00
-- url     : https://prove2.me/theorems/f4f47114-9a76-561c-9d1c-5a200e60af1c
-- title:
--   Origin, not existence, is constrained
-- statement:
--   The minimum viable structure: the property $Q$ is universal over the certified class of eight honest arrangements, an arrangement violating $Q$ exists (real, as an object), and it lies outside the certified class:
--
--   $$(\forall i, Q\ (\mathrm{honestMask}\ i)) \land (\exists arr, \neg Q\ arr) \land (\forall i, \mathrm{noArrangement} \ne \mathrm{honestMask}\ i).$$
--
--   The substrate constraint located by the collision test is on where a witness may originate (outside the class), not on whether it exists.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/InputArrangementToy.lean lines 139-146, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/InputArrangementToy.lean#L139-L146; programme record Run 1557; summary paper v11, doi:10.5281/zenodo.25345243

import Mathlib.Tactic
import Definitions.hex_1e.hex_b1.Def_InputArrangementToy
import Definitions.hex_69.hex_c5.Def_UniversalToy
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy
import Definitions.hex_64.hex_9f.Def_ComposedInstrumentToy
import Definitions.hex_5d.hex_08.Def_Flattening

/-!
# InputArrangementToy — the input as a REAL arrangement; the minimum viable structure

ROOM AK follow-up (the user's "turn the artifact into Lean" request, refined through
three turns: "the existence of the input as a real thing, as a real arrangement of
the combined required filters"; and "find the minimum viable structure").

This file does NOT prove the general-grade atom and makes NO P vs NP claim. It:

  1. NAMES THE MINIMUM VIABLE STRUCTURE (Fig 13) — the smallest list of conditions
     under which "YES carries a checkable witness; NO carries nothing inside the
     class" is a REAL arrangement, not a counting artifact. Five conditions MV1-MV5.
  2. INSTANTIATES it with the banked finite model — ExtrapolationToy's toyTarget,
     the four affine machines, and ComposedInstrumentToy's eight honest masks.
  3. PROVES the arrangement is real: the YES witness is exhibited and checked; the
     NO side has no class-internal witness; the violating arrangement lies OUTSIDE
     the universally-certified class.
  4. STATES the collision test as a constraint on ORIGIN, not EXISTENCE (Room AK):
     the substrate forbids where the witness comes from, not that it exists.

FALSIFICATION DISCIPLINE (the user's point): a general-grade atom restricted to a
FAITHFUL finite sub-model must still work, so failure at this minimum, on a model
that carries the proven input-side asymmetry, legitimately excludes the candidate
(modus tollens). Success here certifies only the SHAPE at finite grade — never the
general atom (Fig 9 :60: the witness is the selection, the filter is not).

GRADE: TOY / finite model only. The general lift stays R3 / OWED. No lower bound
against any circuit class is attempted or banked. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

open InputArrangementToy

open UniversalToy
open ExtrapolationToy
open ComposedInstrumentToy

/-! ### 0. The concrete model (banked pieces, carried forward unchanged) -/



















/-! ### 1. MINIMUM VIABLE STRUCTURE — MV1..MV5, each proved on the concrete model -/

















/-! ### 2. The non-producing verifier (carried) -/





/-! ### 3. CAPSTONE — the minimum viable structure is satisfied by one arrangement -/

theorem InputArrangementToy.collisionConstraintOnOriginNotExistence :
    (∀ i : Fin 8, Q (honestMask i)) ∧
    (∃ arr : Target, ¬ Q arr) ∧
    (∀ i : Fin 8, noArrangement ≠ honestMask i) := by sorry
