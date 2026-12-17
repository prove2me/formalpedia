-- Prove2me | Theorems.hex_f9.hex_01.Thm_GlobalTheory_FlatClosed_coefwise_eq
-- name    : GlobalTheory.FlatClosed.coefwise_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:06.424354+00:00
-- url     : https://prove2.me/theorems/f9019a21-3326-574a-94d1-d7325eb0b0ba
-- title:
--   Flat Closed: coefwise eq
-- statement:
--   The Flat Closed construction uses the coefwise eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L104-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L104-L119

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}

theorem GlobalTheory.FlatClosed.coefwise_eq {v : V n} {T : (V n → ℂ) → ℂ} (h₁ : ∀ f g, f =ᶠ[𝓝 v] g → T f = T g)
    (h₂ : ∀ (k : Fin n × Fin n → ℂ) (f : Fin n × Fin n → V n → ℂ), (∀ i, DifferentiableAt ℝ (f i) v) →
      T (fun u => ∑ i, k i • f i u) = ∑ i, k i • T (f i))
    {α : V n → Alt n} {c : Fin n → Fin n → V n → ℂ} (hc : ∀ a b, DifferentiableAt ℝ (c a b) v)
    (h : ∀ᶠ u in 𝓝 v, α u = ∑ a, ∑ b, c a b u • (dz a * dzb b)) :
    coefwise T α = ∑ a, ∑ b, T (c a b) • (dz a * dzb b) := by sorry
