-- Prove2me | Theorems.hex_dd.hex_ce.Thm_GlobalTheory_GoodTop_topCoeff_finsum
-- name    : GlobalTheory.GoodTop.topCoeff_finsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:48.279338+00:00
-- url     : https://prove2.me/theorems/ddce7a55-8d7f-52d2-a64d-10d943776e36
-- title:
--   Good Top: top Coeff finsum
-- statement:
--   The Good Top construction uses the top Coeff finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeFormCoeffChernPolyEqPolarised.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeFormCoeffChernPolyEqPolarised.lean#L15-L18

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_70.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulCoeffCharpolyRevNegEqSumStatement
import Definitions.hex_27.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffProdOneOneFormsStatement
import Definitions.hex_c0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.topCoeff_finsum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    topCoeff (∑ i ∈ s, f i) = ∑ i ∈ s, topCoeff (f i) := by sorry
