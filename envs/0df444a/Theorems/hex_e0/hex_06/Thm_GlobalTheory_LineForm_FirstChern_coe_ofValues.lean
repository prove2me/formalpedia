-- Prove2me | Theorems.hex_e0.hex_06.Thm_GlobalTheory_LineForm_FirstChern_coe_ofValues
-- name    : GlobalTheory.LineForm.FirstChern.coe_ofValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:32:58.437617+00:00
-- url     : https://prove2.me/theorems/e006f5b7-ed0e-5c43-86d1-8a8f42f87191
-- title:
--   First Chern: coe of Values
-- statement:
--   The First Chern construction uses the coe of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernRealClosed.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernRealClosed.lean#L24-L26

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.FirstChern
open Filter Topology GlobalTheory.HermFrame GlobalTheory.Points
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate

theorem GlobalTheory.LineForm.FirstChern.coe_ofValues {n : ℕ} (α : V n → V n → ℂ) :
    (ofValues α : Alt n) = ∑ a, ∑ b, α (coordVec a) (coordVec b) • (dz a * dzb b) := by sorry
