-- Prove2me | Theorems.hex_ef.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_mem_openSubgroupOf
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.coe_mem_openSubgroupOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:50:49.427711+00:00
-- url     : https://prove2.me/theorems/efdfbe7c-689b-5d58-aa80-3f9776131c50
-- title:
--   Cuspidal Spectrum: coe mem open Subgroup Of
-- statement:
--   The Cuspidal Spectrum construction uses the coe mem open Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L394-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L394-L397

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
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))

theorem GroundTheory.Automorphic.CuspidalSpectrum.coe_mem_openSubgroupOf {u : AdelicGLn.integralFiniteGL K n} (hu : u ∈ U) :
    (u : AdelicGLn.FiniteAdelicGL K n) ∈ (finOpenSubgroup U hU : Set (AdelicGLn.FiniteAdelicGL K n)) := by sorry
