-- Prove2me | Theorems.hex_de.hex_f4.Thm_GlobalTheory_FieldSize_RayExistCurveAny_curveOver_of_rayField_any
-- name    : GlobalTheory.FieldSize.RayExistCurveAny.curveOver_of_rayField_any
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:39.044369+00:00
-- url     : https://prove2.me/theorems/def4ead6-91e2-5f38-ab1d-cfbef2b96988
-- title:
--   Ray Exist Curve Any: curve Over of ray Field any
-- statement:
--   The Ray Exist Curve Any construction uses the curve Over of ray Field any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayFieldAny.lean#L15-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CurveOverOfRayFieldAny.lean#L15-L121

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_9b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CurveOverOfRayField
import Definitions.hex_75.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassFieldStatement
import Definitions.hex_8e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CurveOverOfRayFieldAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.FieldSize.RayExistCurve
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.RayExistCurveAny

theorem GlobalTheory.FieldSize.RayExistCurveAny.curveOver_of_rayField_any : GlobalTheory.NT.RayField → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)), K.map ι = ℚ⟮H.rt0⟯ → ∀ n : ℕ, 3 ≤ n → ∀ F : IntermediateField ℚ ℂ, (∀ M : IntermediateField ℚ (AlgebraicClosure ℚ), (K ≤ M ∧ FiniteDimensional ℚ M ∧ ∀ p : ℕ, (p.Prime ∧ ∃ π : AlgebraicClosure ℚ, π ∈ K ∧ IsIntegral ℤ π ∧ IsIntegral ℤ ((π - 1) / (n : AlgebraicClosure ℚ)) ∧ ∃ σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ, π * σ π = (p : AlgebraicClosure ℚ)) → {v : HeightOneSpectrum (𝓞 M) | ((p : ℕ) : 𝓞 M) ∈ v.asIdeal}.ncard = Module.finrank ℚ M) → M.map ι ≤ F) → GlobalTheory.CompRat.CurveOver H F n := by sorry
