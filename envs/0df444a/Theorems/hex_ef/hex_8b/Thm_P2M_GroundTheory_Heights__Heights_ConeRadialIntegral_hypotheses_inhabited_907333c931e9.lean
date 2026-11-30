-- Prove2me | Theorems.hex_ef.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ConeRadialIntegral_hypotheses_inhabited_907333c931e9
-- name    : P2M_GroundTheory_Heights__Heights_ConeRadialIntegral_hypotheses_inhabited_907333c931e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T13:28:24.176452+00:00
-- url     : https://prove2.me/theorems/ef8b90bf-49f2-4174-9bba-1f3f7264c4b0
-- title:
--   P2 M Ground Theory Heights  Heights Cone Radial Integral hypotheses inhabited 907333c931e9: P2 M Ground Theory Heights  Heights Cone Radial Integral hypotheses inhabited 907333c931e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Radial Integral hypotheses inhabited 907333c931e9 construction uses the P2 M Ground Theory Heights  Heights Cone Radial Integral hypotheses inhabited 907333c931e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsConeTangentAverage.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsConeTangentAverage.lean#L120-L129

import Mathlib
import Definitions.hex_11.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeFibreAverage
import Definitions.hex_ae.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMassOfFibre
import Definitions.hex_8e.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeTangentAverage
import Theorems.hex_76.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AdmissibleAE_hypotheses_inhabited_d72f0e8aca3b
import Theorems.hex_40.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ChowDegreePos_hypotheses_inhabited_7362a1aae6a4
import Theorems.hex_de.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBaseChange_hypotheses_inhabited_d4e9bb785044
import Theorems.hex_01.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSectionVertical_hypotheses_inhabited_25f0794614ab
import Theorems.hex_e1.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_hypotheses_inhabited_b7e6b352f62b
import Theorems.hex_83.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSwap_hypotheses_inhabited_286c010aa601
import Theorems.hex_08.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_hypotheses_inhabited_32f5e648d58c
import Theorems.hex_dd.hex_30.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightMul_hypotheses_inhabited_0cc03fe7f1d0
import Theorems.hex_94.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecursion_hypotheses_inhabited_a59b12a05d49
import Theorems.hex_a8.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_ConeFibreAverage_hypotheses_inhabited_8e8ca043c905
import Theorems.hex_8c.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_ConeFibreDegree_hypotheses_inhabited_7d66142c3999
import Theorems.hex_67.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ConeFubini_hypotheses_inhabited_97d5aec07c5e
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_hypotheses_inhabited_a1fb323fc42c
import Theorems.hex_09.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_ConeMassOfFibre_hypotheses_inhabited_77106a6e7ffc
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_DefectAverage_hypotheses_inhabited_f83caa6d54fd
import Theorems.hex_78.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_DefectSymm_hypotheses_inhabited_3f2a438095c0
import Theorems.hex_38.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FsLogAverage_hypotheses_inhabited_bd29e1850784
import Theorems.hex_0c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_GreenSymmetry_hypotheses_inhabited_2fbf7471ddd6
import Theorems.hex_15.hex_33.Thm_P2M_GroundTheory_Heights__Heights_MahlerMul_hypotheses_inhabited_95e2ae5d82a5
import Theorems.hex_2a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_MahlerSection_hypotheses_inhabited_066629c10381
import Theorems.hex_b6.hex_46.Thm_P2M_GroundTheory_Heights__Heights_PointChowForm_hypotheses_inhabited_be7bb473e8ea
import Theorems.hex_08.hex_96.Thm_P2M_GroundTheory_Heights__Heights_ProperSymm_hypotheses_inhabited_a36bc6ba1f9a
import Theorems.hex_b9.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_SphereMeanLinear_hypotheses_inhabited_1fdf021d66be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Module
open scoped ENNReal
noncomputable section
variable {m n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ConeRadialIntegral_hypotheses_inhabited_907333c931e9 :
    0 < 1 ∧
      (∀ y ∈ {y : EuclideanSpace ℂ (Fin (1 + 1)) | ∀ j : Fin (1 + 1), 1 ≤ (j : ℕ) → y j = 0},
        ∀ t : ℝ, 0 < t → t • y ∈ {y : EuclideanSpace ℂ (Fin (1 + 1)) | ∀ j : Fin (1 + 1), 1 ≤ (j : ℕ) → y j = 0}) ∧
      Measure.hausdorffMeasure ((2 * 1 : ℕ) : ℝ)
          {y : EuclideanSpace ℂ (Fin (1 + 1)) | ‖y‖ < 1 ∧ ∀ j : Fin (1 + 1), 1 ≤ (j : ℕ) → y j = 0} < ⊤ ∧
      Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-r ^ 2))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeRadialIntegral».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_ConeRadialIntegral_hypotheses_inhabited_907333c931e9
