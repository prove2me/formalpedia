-- Prove2me | Theorems.hex_ea.hex_7f.Thm_GlobalTheory_AlmostEt_Inhab_not_isTrData_gaussianInt_one
-- name    : GlobalTheory.AlmostEt.Inhab.not_isTrData_gaussianInt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:36.344385+00:00
-- url     : https://prove2.me/theorems/ea7fcda2-6eaf-422b-b2c0-ae808e39f546
-- title:
--   Inhab: not is Tr Data gaussian Int one
-- statement:
--   The Inhab construction uses the not is Tr Data gaussian Int one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L163-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L163-L174

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab

theorem GlobalTheory.AlmostEt.Inhab.not_isTrData_gaussianInt_one {n : ℕ} (a b : Fin n → GaussianInt) :
    ¬ IsTrData (⊥ : Subalgebra ℤ GaussianInt) ⊤ (fun x => x + star x) a b 1 := by sorry
