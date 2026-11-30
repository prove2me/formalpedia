-- Prove2me | Theorems.hex_e9.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_HT_different_mul_dual_one
-- name    : GlobalTheory.CompanionTheory.Ar.HT.different_mul_dual_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:02:25.490241+00:00
-- url     : https://prove2.me/theorems/e9b157b9-2e7e-44c2-8b27-244af0c20ed4
-- title:
--   HT: different mul dual one
-- statement:
--   The HT construction uses the different mul dual one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L33-L37

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.different_mul_dual_one :
    ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) = 1 := by sorry
