-- Prove2me | Theorems.hex_e5.hex_f0.Thm_TCS500_Atlas_blocked_refutation_checker_correct
-- name    : TCS500.Atlas.blocked_refutation_checker_correct
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:07:49.45628+00:00
-- url     : https://prove2.me/theorems/e5f02862-03c9-5075-adb2-15eb45f2441c
-- title:
--   Correctness and completeness of the Atlas binary CNF refutation checker
-- statement:
--   The raw checker accepts exactly canonically encoded valid traces, agrees with replay on canonical pairs and rejects every certificate for a satisfiable formula. A formula has a finite replayable refutation exactly when it is unsatisfiable. This is unrestricted finite completeness, with no size or machine-clock claim.
-- source:
--   Supporting construction for the positive direction of Atlas TCS-0002, https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/More.lean. For the resolution and blocked-clause proof-system background see https://doi.org/10.4230/LIPIcs.ITCS.2023.101.

import Mathlib
import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker

open AtlasA AtlasCNFRefutation

theorem TCS500.Atlas.blocked_refutation_checker_correct :
    (∀ x : Bits, acceptBytes x = true ↔ verifier x) ∧
    (∀ F T : CNF3, acceptBytes (pair (cnfBytes F) (cnfBytes T)) = replay F T) ∧
    (∀ (F : CNF3) (π : Bits), acceptBytes (pair (cnfBytes F) π) = true → ¬satisfiable F) ∧
    (∀ F : CNF3, (∃ T : CNF3, replay F T = true) ↔ ¬satisfiable F) := by sorry
