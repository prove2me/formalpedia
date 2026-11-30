-- Prove2me | Theorems.hex_e3.hex_e0.Thm_GlobalTheory_KeyPow_Test_degree_of_integral
-- name    : GlobalTheory.KeyPow.Test.degree_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:46.756187+00:00
-- url     : https://prove2.me/theorems/e3e0c0fa-cdc2-5d69-8a74-b391b0b8ca26
-- title:
--   Test: degree of integral
-- statement:
--   The Test construction uses the degree of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L169-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L169-L177

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
open NumberField IsDedekindDomain

theorem GlobalTheory.KeyPow.Test.degree_of_integral (hU : ThetaUnifAV) (h : KeyDegreeSt) {K : Type} [Field K] [NumberField K]
    (x₀ : KeyIn (𝓞 K)) : ∃ (x : KeyIn K) (nth nη : (K →+* ℂ) → ℝ), KeyPB x x₀ (algebraMap (𝓞 K) K) ∧
      (∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ IsArchNorm x' (nth σ) (nη σ)) ∧
      ∑ σ : K →+* ℂ, (4 * Real.log (nth σ) + 2 * Real.log (nη σ)) =
        2 * x.P.g * Module.finrank ℚ K * Real.log (2 * Real.pi) := by sorry
