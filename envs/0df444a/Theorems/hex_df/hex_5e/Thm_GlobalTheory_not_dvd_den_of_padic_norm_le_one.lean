-- Prove2me | Theorems.hex_df.hex_5e.Thm_GlobalTheory_not_dvd_den_of_padic_norm_le_one
-- name    : GlobalTheory.not_dvd_den_of_padic_norm_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:58:03.606171+00:00
-- url     : https://prove2.me/theorems/df5ed07d-fbdd-5326-a314-7c197bf7edc2
-- title:
--   Global Theory: not dvd den of padic norm le one
-- statement:
--   The Global Theory construction uses the not dvd den of padic norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicCoeffDenominatorBoundOfBoundedRoots.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicCoeffDenominatorBoundOfBoundedRoots.lean#L11-L31

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMultisetSumLeOfForallLeUltrametric
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory
open Polynomial

theorem GlobalTheory.not_dvd_den_of_padic_norm_le_one (p : ℕ) [Fact p.Prime] (c : ℚ)
    (hc : ‖(c : ℚ_[p])‖ ≤ 1) : ¬ p ∣ c.den := by sorry
