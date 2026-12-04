-- Prove2me | Theorems.hex_e4.hex_26.Thm_GlobalTheory_Dict_ShortPoint_zCard_eq
-- name    : GlobalTheory.Dict.ShortPoint.zCard_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:30:15.420637+00:00
-- url     : https://prove2.me/theorems/e426a146-0ec6-5eef-877f-58f55158205f
-- title:
--   Short Point: z Card eq
-- statement:
--   The Short Point construction uses the z Card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NormShortGeneratorEvalLeOrthonormalFrame.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NormShortGeneratorEvalLeOrthonormalFrame.lean#L88-L93

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaValueComplexPointEqClassicalThetaStatement
import Definitions.hex_cc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLiftStatement
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_59.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProjAEqSumReps
import Definitions.hex_78.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetTranslateProjectedVacuumLeStatement
import Definitions.hex_17.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneousStatement
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_d1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormShortGeneratorEvalLeOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ShortPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
omit [IsCMField E]

theorem GlobalTheory.Dict.ShortPoint.zCard_eq (Λ : GenLat E n) (h : stdLat E n = stdL E n) {N M : ℕ} (hN : Λ.LevOK N M) (r : ℕ) :
    Λ.zCard N r = Λ.mIdx N r * ((stdL E n).toAddSubgroup.relIndex Λ.La.toAddSubgroup) ^ r := by sorry
