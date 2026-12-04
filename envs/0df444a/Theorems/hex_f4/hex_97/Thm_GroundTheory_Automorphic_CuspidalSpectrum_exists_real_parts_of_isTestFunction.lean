-- Prove2me | Theorems.hex_f4.hex_97.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_real_parts_of_isTestFunction
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_real_parts_of_isTestFunction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:25:05.764737+00:00
-- url     : https://prove2.me/theorems/f4976724-a175-5f8f-8336-a70f5b6e8488
-- title:
--   Cuspidal Spectrum: exists real parts of is Test Function
-- statement:
--   The Cuspidal Spectrum construction uses the exists real parts of is Test Function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L222-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsArchConv.lean#L222-L238

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_real_parts_of_isTestFunction {κ : archGroup K n → ℂ}
    (hκ : (isExpLieAlgebra K n).IsTestFunction κ) :
    ∃ βr βi : ArchMatrix K n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) βr ∧ HasCompactSupport βr ∧
      tsupport βr ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) βi ∧ HasCompactSupport βi ∧
      tsupport βi ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) ∧
      ∀ a : archGroup K n, κ a = (βr ((a : ArchUnits K n) : ArchMatrix K n) : ℂ) +
        (βi ((a : ArchUnits K n) : ArchMatrix K n) : ℂ) * Complex.I := by sorry
