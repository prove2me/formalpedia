-- Prove2me | Theorems.hex_dd.hex_09.Thm_ElliottHalberstam_exists_nat_pow_le
-- name    : ElliottHalberstam.exists_nat_pow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:02:16.464985+00:00
-- url     : https://prove2.me/theorems/dd09e5f9-833f-5e68-bd11-411ea8d5d97c
-- title:
--   Choosing the Taylor truncation length
-- statement:
--   For every $B \ge 1$ there is an integer $M \ge 1$ with
--   $$4B\,(3/4)^{M} \le \tfrac12 \qquad\text{and}\qquad M \le 4\log(8B) + 2.$$
--
--   _Role:_ fixes how many Taylor terms are kept in Estermann's argument.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelApplication.lean#L36-L58

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_nat_pow_le {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2 ∧ (M : ℝ) ≤ 4 * Real.log (8 * B) + 2 := by sorry
