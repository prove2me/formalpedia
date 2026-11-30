-- Prove2me | Theorems.hex_e7.hex_04.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_tsum_shell
-- name    : GroundTheory.Automorphic.GodementJacquet.lintegral_eq_tsum_shell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:08.608319+00:00
-- url     : https://prove2.me/theorems/e7041060-92ff-5062-89ee-88d7f45aaeca
-- title:
--   Godement Jacquet: lintegral eq tsum shell
-- statement:
--   The Godement Jacquet construction uses the lintegral eq tsum shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaCore.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJZetaCore.lean#L42-L45

import Mathlib
import Definitions.hex_ef.hex_7d.Def_GroundTheory_AutomorphicForms_GL2_GJInducedCoeff
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GodementJacquet.lintegral_eq_tsum_shell (μ : Measure (GL (Fin n) F)) (H : GL (Fin n) F → ℝ≥0∞) :
    ∫⁻ g, H g ∂μ = ∑' k : ℤ, ∫⁻ g in {g : GL (Fin n) F | ordDet g = k}, H g ∂μ := by sorry
