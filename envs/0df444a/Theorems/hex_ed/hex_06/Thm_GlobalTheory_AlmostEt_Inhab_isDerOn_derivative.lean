-- Prove2me | Theorems.hex_ed.hex_06.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_derivative
-- name    : GlobalTheory.AlmostEt.Inhab.isDerOn_derivative
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:58.552693+00:00
-- url     : https://prove2.me/theorems/ed06235d-abae-4351-84a5-a75def3b7911
-- title:
--   Inhab: is Der On derivative
-- statement:
--   The Inhab construction uses the is Der On derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L110-L115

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

theorem GlobalTheory.AlmostEt.Inhab.isDerOn_derivative :
    IsDerOn (⊤ : Subalgebra ℚ (Polynomial ℚ))
      (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) ∧
    Polynomial.derivative (Polynomial.X : Polynomial ℚ) = 1 := by sorry
