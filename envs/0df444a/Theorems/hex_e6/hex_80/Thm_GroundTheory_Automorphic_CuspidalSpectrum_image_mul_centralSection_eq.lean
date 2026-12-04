-- Prove2me | Theorems.hex_e6.hex_80.Thm_GroundTheory_Automorphic_CuspidalSpectrum_image_mul_centralSection_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.image_mul_centralSection_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:04.253701+00:00
-- url     : https://prove2.me/theorems/e6800692-aecc-5c8e-ad1d-8bfe9f94c4c5
-- title:
--   Cuspidal Spectrum: image mul central Section eq
-- statement:
--   The Cuspidal Spectrum construction uses the image mul central Section eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L489-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L489-L511

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.image_mul_centralSection_eq (hn : 0 < n) (E : Set (normOneGL K n)) :
    (fun p : normOneGL K n × {r : ℝ // 0 < r} => (p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2) ''
        (E ×ˢ posRealUnitInterval) =
      retractOne ⁻¹' E ∩ detModule K n ⁻¹' posRealUnitInterval := by sorry
