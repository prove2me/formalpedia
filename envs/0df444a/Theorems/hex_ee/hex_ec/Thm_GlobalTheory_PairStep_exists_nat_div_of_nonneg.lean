-- Prove2me | Theorems.hex_ee.hex_ec.Thm_GlobalTheory_PairStep_exists_nat_div_of_nonneg
-- name    : GlobalTheory.PairStep.exists_nat_div_of_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:15:21.080936+00:00
-- url     : https://prove2.me/theorems/eeecd6af-f6da-5f74-95f7-b17bfd7ddd7e
-- title:
--   Pair Step: exists nat div of nonneg
-- statement:
--   The Pair Step construction uses the exists nat div of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngehrnSiuCutLowerCentreDimension.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngehrnSiuCutLowerCentreDimension.lean#L28-L33

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_8e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorNonKltPointsNumericallyMultipleStatement
import Definitions.hex_dd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalLogCanonicalThresholdAtPointStatement
import Definitions.hex_a4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonKltLocusDimLtAfterPerturbation
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleAddNefIsAmple
import Definitions.hex_67.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMulIntersectionLeOfNefClassOnClosed
import Definitions.hex_01.hex_c6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefLineBundleNumericalTheoremsProof
import Definitions.hex_b6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltAtAddSmulOfLcAt
import Definitions.hex_3b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberCurveOfClassEqSmulAdd
import Definitions.hex_e0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultNsmulOfQadd
import Definitions.hex_5a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngehrnSiuCutLowerCentreDimension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairStep

theorem GlobalTheory.PairStep.exists_nat_div_of_nonneg (q : ℚ) (hq : 0 ≤ q) : ∃ a b : ℕ, 0 < b ∧ q = a / b := by sorry
