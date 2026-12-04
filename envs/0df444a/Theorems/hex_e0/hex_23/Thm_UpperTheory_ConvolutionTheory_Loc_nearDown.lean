-- Prove2me | Theorems.hex_e0.hex_23.Thm_UpperTheory_ConvolutionTheory_Loc_nearDown
-- name    : UpperTheory.ConvolutionTheory.Loc.nearDown
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:54.48959+00:00
-- url     : https://prove2.me/theorems/e02328c0-c3cb-51d8-89fd-a516a0c5382b
-- title:
--   Loc: near Down
-- statement:
--   The Loc construction uses the near Down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/NearDown.lean#L242-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/NearDown.lean#L242-L364

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_71.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ConjDesc
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
import Definitions.hex_cb.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_TwOrbConj
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
import Definitions.hex_6c.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RigidNear
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_ff.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ExtCont
import Definitions.hex_ca.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_CentComm
import Definitions.hex_f6.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarComm
import Definitions.hex_bd.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarConj
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_Unimod
import Definitions.hex_0c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NearDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open UpperTheory.ConvolutionTheory.Loc.NearIdentityDescent UpperTheory.ConvolutionTheory.Loc.BallG UpperTheory.V.Z.Tf.Orb

theorem UpperTheory.ConvolutionTheory.Loc.nearDown :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
        [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], ∀ σ : E ≃ₐ[k] E, (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) →
      ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
        (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k)), μE.IsHaarMeasure → μk.IsHaarMeasure → ∃ ρ : ValueGroupWithZero E, 0 < ρ ∧ ∀ φ ∈ SB (GL (Fin n) E), Function.support φ ⊆ ball n ρ →
        ∃ f ∈ SB (GL (Fin n) k), Match σ μE μk φ f := by sorry
