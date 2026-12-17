-- Prove2me | Theorems.hex_e5.hex_9f.Thm_GlobalTheory_ChernWeilLine_lintegral_toV_preimage
-- name    : GlobalTheory.ChernWeilLine.lintegral_toV_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:27:01.47924+00:00
-- url     : https://prove2.me/theorems/e59f3924-df15-5095-b1ea-b36c816bc955
-- title:
--   Chern Weil Line: lintegral to V preimage
-- statement:
--   The Chern Weil Line construction uses the lintegral to V preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartIndependentDegreePotential.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartIndependentDegreePotential.lean#L14-L19

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernWeilLine

theorem GlobalTheory.ChernWeilLine.lintegral_toV_preimage {D : ℕ} (g : V D → ℝ≥0∞) (U : Set (V D)) :
    ∫⁻ z in GlobalTheory.FinChart.toV D ⁻¹' U, g (GlobalTheory.FinChart.toV D z) = ∫⁻ v in U, g v := by sorry
