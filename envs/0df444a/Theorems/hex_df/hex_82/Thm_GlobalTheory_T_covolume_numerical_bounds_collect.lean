-- Prove2me | Theorems.hex_df.hex_82.Thm_GlobalTheory_T_covolume_numerical_bounds_collect
-- name    : GlobalTheory.T.covolume_numerical_bounds_collect
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:16:48.089567+00:00
-- url     : https://prove2.me/theorems/df82a2b5-3529-4b7d-ad88-3dc4efbc53e9
-- title:
--   T: covolume numerical bounds collect
-- statement:
--   The T construction uses the covolume numerical bounds collect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeNumericalBoundsCollectStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeNumericalBoundsCollectStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNumericalBoundsCollect
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNumericalBoundsCollectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covolume_numerical_bounds_collect : ∀ (CG CB f r Lb S N0 sz c₁ q ℓ lb dd : ℝ), 0 ≤ CG → 0 ≤ CB → 1 ≤ f → 1 ≤ r → 1 ≤ Lb → 0 ≤ S → 0 ≤ q → q ≤ r → 0 ≤ ℓ → ℓ ≤ 3 * Lb → |c₁| ≤ 9 * r * Lb → 0 ≤ N0 → N0 ≤ S + f * (4 * (f * r + 1) + 1) → 0 ≤ sz → sz ≤ (1 + r) * S + r * f * (4 * (f * r + 1) + 1) → lb ≤ CB * (f * r * Lb) ^ 2 → dd ≤ 391 / 2 * (f * r * Lb) ^ 2 → (f * r + 1) * (2 * (f * r) * Real.log (2 * Real.pi)) + ((|c₁| + q * ℓ) * N0 + lb + dd + 1) + CG * (f * r * Lb) ^ 2 * sz ≤ (11 * CG + CB + 500) * ((f * r * Lb) ^ 3 * S + (f * r * Lb) ^ 5) := by sorry
