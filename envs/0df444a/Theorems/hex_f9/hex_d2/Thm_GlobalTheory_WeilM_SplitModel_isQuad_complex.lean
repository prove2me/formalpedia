-- Prove2me | Theorems.hex_f9.hex_d2.Thm_GlobalTheory_WeilM_SplitModel_isQuad_complex
-- name    : GlobalTheory.WeilM.SplitModel.isQuad_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:51.737+00:00
-- url     : https://prove2.me/theorems/f9d2662e-d0f6-5e07-a1f8-06b28d8d42f9
-- title:
--   Split Model: is Quad complex
-- statement:
--   The Split Model construction uses the is Quad complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L391-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L391-L394

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel

theorem GlobalTheory.WeilM.SplitModel.isQuad_complex : IsQuad (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) Complex.I := by sorry
