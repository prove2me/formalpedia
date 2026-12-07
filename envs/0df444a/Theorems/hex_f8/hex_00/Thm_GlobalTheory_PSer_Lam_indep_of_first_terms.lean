-- Prove2me | Theorems.hex_f8.hex_00.Thm_GlobalTheory_PSer_Lam_indep_of_first_terms
-- name    : GlobalTheory.PSer.Lam_indep_of_first_terms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:49.10765+00:00
-- url     : https://prove2.me/theorems/f800e4f1-e6b7-5b2b-a682-16a969b1ed31
-- title:
--   PSer: Lam indep of first terms
-- statement:
--   The PSer construction uses the Lam indep of first terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusSeriesLinearIndependentOfFirstTer.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusSeriesLinearIndependentOfFirstTer.lean#L14-L46

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusDoubleSeriesHasSumAndNormBoundsStatement
import Definitions.hex_73.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLeStatement
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesRadiusSizeLawsStatement
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApproxStatement
import Definitions.hex_8e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndepOverPadicOfIndepModPrimeStatement
import Definitions.hex_78.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.Lam_indep_of_first_terms : ∀ (l : ℕ) [Fact l.Prime] (h d : ℕ) (r : ℝ) (y : Fin d → ℕ → Fl l), 2 ≤ h → 0 ≤ r → r < 1 → (∀ a k, ‖sh (y a k)‖ ≤ r) → (∀ n : Fin d → ℕ, ‖sh (∑ a, n a • y a 0)‖ ≤ r ^ l ^ h → ∀ a, l ∣ n a) → ∀ c : Fin d → ℚ_[l], (∀ j : ℕ, j < 2 → ∑ a, algebraMap ℚ_[l] ℂ_[l] (c a) * abelian₂ h j (y a) = 0) → c = 0 := by sorry
