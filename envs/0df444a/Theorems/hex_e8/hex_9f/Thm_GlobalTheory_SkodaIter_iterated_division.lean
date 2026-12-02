-- Prove2me | Theorems.hex_e8.hex_9f.Thm_GlobalTheory_SkodaIter_iterated_division
-- name    : GlobalTheory.SkodaIter.iterated_division
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:58:42.053844+00:00
-- url     : https://prove2.me/theorems/e89fe6dc-ab39-5010-bcbb-c44042bc54c1
-- title:
--   Skoda Iter: iterated division
-- statement:
--   The Skoda Iter construction uses the iterated division property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IntegrandAemeasurable.lean#L271-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IntegrandAemeasurable.lean#L271-L323

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem GlobalTheory.SkodaIter.iterated_division : ∀ (n : ℕ), 2 ≤ n → ∀ (U : Set (V n)), IsOpen U → IsPreconnected U →
    ∀ (s : Fin n → V n → ℂ) (k0 : Fin n), (∀ k, DifferentiableOn ℂ (s k) U) → (∃ z ∈ U, s k0 z ≠ 0) →
    (∃ S : EtaleStein n {z | z ∈ U ∧ s k0 z ≠ 0}, S.z = Subtype.val) →
    ∀ ph0 : V n → ℝ, ContDiffOn ℝ ∞ ph0 U →
    (∀ z ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => ((ph0 w : ℝ) : ℂ)) z ξ).re) →
    ∀ (a : ℕ) (F : V n → ℂ), DifferentiableOn ℂ F U →
    ∫⁻ z in U, ENNReal.ofReal (‖F z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-((a : ℝ) + n - 1 / 2)) * Real.exp (-ph0 z)) < ⊤ →
    ∃ H : (Fin n → ℕ) → V n → ℂ, (∀ α, DifferentiableOn ℂ (H α) U ∧
      ∫⁻ z in U, ENNReal.ofReal (‖H α z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-((n : ℝ) - 1 / 2)) * Real.exp (-ph0 z)) < ⊤) ∧
      ∀ z ∈ U, F z = ∑ α ∈ Finset.Nat.antidiagonalTuple n a, (∏ k, s k z ^ α k) * H α z := by sorry
