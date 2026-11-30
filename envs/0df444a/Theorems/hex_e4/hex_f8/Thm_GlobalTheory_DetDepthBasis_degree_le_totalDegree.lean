-- Prove2me | Theorems.hex_e4.hex_f8.Thm_GlobalTheory_DetDepthBasis_degree_le_totalDegree
-- name    : GlobalTheory.DetDepthBasis.degree_le_totalDegree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:51:05.729122+00:00
-- url     : https://prove2.me/theorems/e4f83810-6dc5-50db-a718-e72d2dab148f
-- title:
--   Det Depth Basis: degree le total Degree
-- statement:
--   The Det Depth Basis construction uses the degree le total Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBasisChangeInvaria.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBasisChangeInvaria.lean#L94-L98

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartIndependentClosedField
import Definitions.hex_c9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvaria
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DetDepthBasis
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]

theorem GlobalTheory.DetDepthBasis.degree_le_totalDegree {σ : Type} {P : MvPolynomial σ C} {α : σ →₀ ℕ} (h : α ∈ P.support) :
    α.degree ≤ P.totalDegree := by sorry
