-- Prove2me | Theorems.hex_f1.hex_76.Thm_GlobalTheory_coe_leftTranslateSmoothEnd
-- name    : GlobalTheory.coe_leftTranslateSmoothEnd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:57:10.067878+00:00
-- url     : https://prove2.me/theorems/f17628fe-a62e-426b-860e-7b298e84b8a7
-- title:
--   Global Theory: coe left Translate Smooth End
-- statement:
--   The Global Theory construction uses the coe left Translate Smooth End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftTranslateSmoothCommuteLeftInvariantOps.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftTranslateSmoothCommuteLeftInvariantOps.lean#L26-L29

import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZeroMemSolSet
import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_81.hex_56.Def_GroundTheory_AutomorphicForms_HarishChandraInvariance_Compact
import Definitions.hex_19.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftTranslateSmoothCommuteLeftInvariantOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros.D.EllReg GlobalTheory.HCA MeasureTheory GroundTheory.Automorphic
open scoped ContDiff
open GlobalTheory
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}

theorem GlobalTheory.coe_leftTranslateSmoothEnd (h : IsExpLieAlgebra G 𝔤) (g : G)
    (f : h.smoothFuns (F := ℂ)) (y : G) :
    ((leftTranslateSmoothEnd h g f : h.smoothFuns (F := ℂ)) : G → ℂ) y = (f : G → ℂ) (g * y) := by sorry
