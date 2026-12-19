-- Prove2me | Theorems.hex_dd.hex_8e.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_ent_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.ent_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:11:53.635652+00:00
-- url     : https://prove2.me/theorems/dd8e4e24-69f5-5f4b-bc43-cc88e1c69fa5
-- title:
--   Rank Two Descent: ent of
-- statement:
--   The Rank Two Descent construction uses the ent of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ThetaPhi.lean#L158-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ThetaPhi.lean#L158-L166

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_11.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormThetaSeriesSiegelSetLeExp
import Definitions.hex_17.hex_1b.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormAdmissibleBaseChangeSiegelSetLe
import Definitions.hex_a0.hex_ce.Def_Development_AutomorphicArithmetic_WhittakerHecke_AutomorphicFormBaseChangeRatSL2MulInvariant
import Definitions.hex_14.hex_85.Def_Development_AutomorphicArithmetic_WhittakerHecke_ThetaSeriesRatSL2MulInvariant
import Definitions.hex_b5.hex_bb.Def_Development_AutomorphicArithmetic_WhittakerHecke_ThetaSeriesPoissonFunctionalEquation
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
import Definitions.hex_20.hex_38.Def_Development_AutomorphicArithmetic_WhittakerHecke_ContinuousGL2BaseChangeDiagUnitInfiniteIdele
import Definitions.hex_3f.hex_51.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurableThetaSeriesCompContinuous
import Definitions.hex_82.hex_3d.Def_Development_AutomorphicArithmetic_WhittakerHecke_DifferentiableIntegralExpMulOfRapidDecay
import Definitions.hex_bf.hex_60.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormIntegralUnitaryHeckeCharFundDomainLe
import Definitions.hex_63.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ThetaPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.ent_of :
    Ent := by sorry
