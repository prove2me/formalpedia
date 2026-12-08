-- Prove2me | Theorems.hex_df.hex_89.Thm_GlobalTheory_AutGrowth_SmoothingDeriv_chart_smoothing
-- name    : GlobalTheory.AutGrowth.SmoothingDeriv.chart_smoothing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:10:01.453692+00:00
-- url     : https://prove2.me/theorems/df8929e5-4e45-596b-b4a5-8cc17cf33812
-- title:
--   Smoothing Deriv: chart smoothing
-- statement:
--   The Smoothing Deriv construction uses the chart smoothing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L89-L105

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.AutGrowth.SmoothingDeriv

theorem GlobalTheory.AutGrowth.SmoothingDeriv.chart_smoothing (ν : Measure (Lie E a)) (α : Lie E a → ℂ) (ψ : GA E a → ℂ) (g : GA E a) :
    chart (smoothing ν α ψ) g = fun z => ∫ y, α y * chart ψ g (lmul z y) ∂ν := by sorry
