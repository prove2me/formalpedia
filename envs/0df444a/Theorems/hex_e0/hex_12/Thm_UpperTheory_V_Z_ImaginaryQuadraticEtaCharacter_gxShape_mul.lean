-- Prove2me | Theorems.hex_e0.hex_12.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxShape_mul
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxShape_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:57:02.971317+00:00
-- url     : https://prove2.me/theorems/e0128075-df0f-5dad-8000-a50b2c5f2a8a
-- title:
--   Imaginary Quadratic Eta Character: gx Shape mul
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the gx Shape mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxDefs.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxDefs.lean#L19-L25

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxShape_mul {q : ℂ} {γ₁ γ₂ : RatFunc ℂ} {P₁ P₂ : ℂ[X]} (h₁ : GxShape q γ₁ P₁) (h₂ : GxShape q γ₂ P₂) :
    GxShape q (γ₁ * γ₂) (P₁ * P₂) := by sorry
