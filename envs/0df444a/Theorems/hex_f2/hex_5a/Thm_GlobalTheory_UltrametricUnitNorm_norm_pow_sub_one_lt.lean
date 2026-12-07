-- Prove2me | Theorems.hex_f2.hex_5a.Thm_GlobalTheory_UltrametricUnitNorm_norm_pow_sub_one_lt
-- name    : GlobalTheory.UltrametricUnitNorm.norm_pow_sub_one_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:27.256591+00:00
-- url     : https://prove2.me/theorems/f25a280d-fd28-5df9-bfa1-772f7d50baa0
-- title:
--   Ultrametric Unit Norm: norm pow sub one lt
-- statement:
--   The Ultrametric Unit Norm construction uses the norm pow sub one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L12-L19

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.UltrametricUnitNorm.norm_pow_sub_one_lt {u : K} (hu : ‖u‖ = 1) (h : ‖u - 1‖ < 1) (i : ℕ) : ‖u ^ i - 1‖ < 1 := by sorry
