-- Prove2me | Theorems.hex_dd.hex_5f.Thm_GlobalTheory_FlagCell2_TopPow_prod_eq_zero_of_pair
-- name    : GlobalTheory.FlagCell2.TopPow.prod_eq_zero_of_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:24:31.298835+00:00
-- url     : https://prove2.me/theorems/dd5f8c6d-9d29-5456-950d-b3ce1cfd3606
-- title:
--   Top Pow: prod eq zero of pair
-- statement:
--   The Top Pow construction uses the prod eq zero of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L25-L28

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DzWedgeDzbarSumPowCardEqFactorialDetProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.TopPow
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem GlobalTheory.FlagCell2.TopPow.prod_eq_zero_of_pair {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → R) {i j : ι} (hij : i ≠ j)
    (h : f i * f j = 0) : ∏ k, f k = 0 := by sorry
