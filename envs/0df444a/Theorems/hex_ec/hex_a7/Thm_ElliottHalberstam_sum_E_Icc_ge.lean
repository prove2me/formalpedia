-- Prove2me | Theorems.hex_ec.hex_a7.Thm_ElliottHalberstam_sum_E_Icc_ge
-- name    : ElliottHalberstam.sum_E_Icc_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:30.088412+00:00
-- url     : https://prove2.me/theorems/eca79067-c2e9-55d2-975e-79e2362918b4
-- title:
--   ∑_{q ≤ x} E(x; q) ≥ π(x)/4 - 1 for x ≥ 2
-- statement:
--   `∑_{q ≤ x} E(x; q) ≥ π(x)/4 - 1` for `x ≥ 2`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Endpoint.lean#L64-L99

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.sum_E_Icc_ge {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ q ∈ Icc 1 x, E x q := by sorry
