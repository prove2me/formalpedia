-- Prove2me | Theorems.hex_e0.hex_22.Thm_GlobalTheory_ToddLow_hc_mul_X_zero
-- name    : GlobalTheory.ToddLow.hc_mul_X_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:25:39.710228+00:00
-- url     : https://prove2.me/theorems/e022e038-a22b-5fe8-a82f-cbb8a91515b4
-- title:
--   Todd Low: hc mul X zero
-- statement:
--   The Todd Low construction uses the hc mul X zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToddPartLowDegree.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToddPartLowDegree.lean#L32-L35

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToddPartLowDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.ToddLow
open MvPolynomial
variable {σ : Type}

theorem GlobalTheory.ToddLow.hc_mul_X_zero (f : MvPolynomial σ ℚ) (i : σ) :
    homogeneousComponent 0 (f * MvPolynomial.X i) = 0 := by sorry
