-- Prove2me | Theorems.hex_df.hex_32.Thm_GlobalTheory_GaussGauge_minorProd_mem_minorSpan
-- name    : GlobalTheory.GaussGauge.minorProd_mem_minorSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:39:41.222294+00:00
-- url     : https://prove2.me/theorems/df32daa5-59b8-55fc-853f-1762aa6d9c18
-- title:
--   Gauss Gauge: minor Prod mem minor Span
-- statement:
--   The Gauss Gauge construction uses the minor Prod mem minor Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L306-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L306-L308

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.GaussGauge.minorProd_mem_minorSpan (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → ℂ) (φ : T → Fin q → κ → ℂ) : minorProd c c' ε φ ∈ minorSpan κ c c' := by sorry
