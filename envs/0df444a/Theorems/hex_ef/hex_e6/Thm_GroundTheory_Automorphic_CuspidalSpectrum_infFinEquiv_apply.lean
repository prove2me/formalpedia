-- Prove2me | Theorems.hex_ef.hex_e6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_infFinEquiv_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.infFinEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:50:36.412489+00:00
-- url     : https://prove2.me/theorems/efe6fd87-e96c-56ae-8836-9a67e6ed37ed
-- title:
--   Cuspidal Spectrum: inf Fin Equiv apply
-- statement:
--   The Cuspidal Spectrum construction uses the inf Fin Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L486-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L486-L487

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.infFinEquiv_apply (p : archGroup K n × AdelicGLn.FiniteAdelicGL K n) :
    infFinEquiv K n p = infEmb K n p.1 * finEmb K n p.2 := by sorry
