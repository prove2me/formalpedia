-- Prove2me | Theorems.hex_f3.hex_9d.Thm_GlobalTheory_PlaceInt_FormSum_sim_two_sided
-- name    : GlobalTheory.PlaceInt.FormSum.sim_two_sided
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:32:33.6303+00:00
-- url     : https://prove2.me/theorems/f39d3a48-07c0-5097-9b14-a495593202b7
-- title:
--   Form Sum: sim two sided
-- statement:
--   The Form Sum construction uses the sim two sided property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SumHarmonicValuesFormalKernelSimilitude.lean#L133-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SumHarmonicValuesFormalKernelSimilitude.lean#L133-L150

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Definitions.hex_87.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentialsStatement
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGaugeStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatioStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConnectionValueLevelKappaMulPullbackStatement
import Definitions.hex_38.hex_25.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleEq
import Definitions.hex_d1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProductStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_a0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModelStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPointStatement
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf

theorem GlobalTheory.PlaceInt.FormSum.sim_two_sided {O : Type} [CommRing O] [IsDomain O] {n : ℕ} (s mu : Matrix (Fin n) (Fin n) O) (c : O) (hc : c ≠ 0)
    (h : s * mu = c • (1 : Matrix (Fin n) (Fin n) O)) :
    mu.det ≠ 0 ∧ mu * s = c • (1 : Matrix (Fin n) (Fin n) O) := by sorry
