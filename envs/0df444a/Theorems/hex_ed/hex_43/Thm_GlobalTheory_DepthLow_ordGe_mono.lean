-- Prove2me | Theorems.hex_ed.hex_43.Thm_GlobalTheory_DepthLow_ordGe_mono
-- name    : GlobalTheory.DepthLow.ordGe_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:18:28.438431+00:00
-- url     : https://prove2.me/theorems/ed43b01c-985d-4081-8156-ae9d5da41b26
-- title:
--   Depth Low: ord Ge mono
-- statement:
--   The Depth Low construction uses the ord Ge mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDepthLowerBoundSaturatedEvenType.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDepthLowerBoundSaturatedEvenType.lean#L41-L43

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_b4.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_EqZeroOfVecMulTmat
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_66.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentValuationDetPowBoundsStatement
import Definitions.hex_df.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAStatement
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Definitions.hex_92.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowCountAllBoundsStatement
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasis
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBases
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDepthLowerBoundSaturatedEvenType
import Theorems.hex_35.hex_c6.Thm_GlobalTheory_DepthRadii_ordGe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthLow
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.DepthLow.ordGe_mono {M : ℕ} {ρ : Fin M → ℝ} {g : MvPowerSeries (Fin M) C} {r r' : ℝ}
    (h : OrdGe v ρ g r) (hr : r' ≤ r) : OrdGe v ρ g r' := by sorry
