-- Prove2me | Theorems.hex_e3.hex_ca.Thm_GlobalTheory_PowerEqOneClose_norm_pow_sub_one_le
-- name    : GlobalTheory.PowerEqOneClose.norm_pow_sub_one_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:21.481594+00:00
-- url     : https://prove2.me/theorems/e3ca3b46-52b8-40a1-8423-47a65b1d63f6
-- title:
--   Power Eq One Close: norm pow sub one le
-- statement:
--   The Power Eq One Close construction uses the norm pow sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOne.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOne.lean#L7-L16

import Mathlib
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowerEqOneClose

theorem GlobalTheory.PowerEqOneClose.norm_pow_sub_one_le {K : Type u_1} [NormedField K] [IsUltrametricDist K] (u : K)
    (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by sorry
