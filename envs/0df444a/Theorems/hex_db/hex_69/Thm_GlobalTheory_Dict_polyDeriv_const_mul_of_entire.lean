-- Prove2me | Theorems.hex_db.hex_69.Thm_GlobalTheory_Dict_polyDeriv_const_mul_of_entire
-- name    : GlobalTheory.Dict.polyDeriv_const_mul_of_entire
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:14:18.592906+00:00
-- url     : https://prove2.me/theorems/db697f26-5591-54dd-a7f3-5f792e7429c3
-- title:
--   Dict: poly Deriv const mul of entire
-- statement:
--   The Dict construction uses the poly Deriv const mul of entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevelTranslateJetNeZero.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevelTranslateJetNeZero.lean#L27-L38

import Mathlib
import Definitions.hex_5c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZeroStatement
import Definitions.hex_06.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaIdealLatticeEqSumLevelTranslatesStatement
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_d4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevelTranslateJetNeZero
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
open GlobalTheory GlobalTheory.Dict

theorem GlobalTheory.Dict.polyDeriv_const_mul_of_entire {σ W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (P : MvPolynomial σ ℂ) (u : σ → W) (c : ℂ) {T : W → ℂ}
    (hG : Differentiable ℂ fun z => c * T z) (x : W) :
    I2.polyDeriv P u (fun z => c * T z) x = c * I2.polyDeriv P u T x := by sorry
