-- Prove2me | Theorems.hex_e0.hex_ad.Thm_UpperTheory_ConvolutionTheory_H_thMatch
-- name    : UpperTheory.ConvolutionTheory.H.thMatch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:49:54.021767+00:00
-- url     : https://prove2.me/theorems/e0ad727e-5489-576d-bf84-d62d702e0c8b
-- title:
--   H: th Match
-- statement:
--   The H construction uses the th Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/ThMatch.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/ThMatch.lean#L55-L80

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_76.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ElemMatch
import Definitions.hex_ca.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DefBridge
import Definitions.hex_d7.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_UnrQ
import Definitions.hex_e6.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.thMatch :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], PositivityTheory.Rg.Tf.Loc.IsUnramifiedLoc k E →
      ∀ σ : E ≃ₐ[k] E, (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) →
      ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
        (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k)) [μE.IsHaarMeasure] [μk.IsHaarMeasure],
      ∀ a : Fin n → ℤ, StrictAnti a → UpperTheory.ConvolutionTheory.Loc.Match σ μE μk (th μE a) (th μk ((Module.finrank k E : ℤ) • a)) := by sorry
