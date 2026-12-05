-- Prove2me | Theorems.hex_de.hex_15.Thm_Kyprianou_Ch09_stageC_result_9_10_esscher_mgf
-- name    : Kyprianou.Ch09.stageC_result_9_10_esscher_mgf
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:34.742947+00:00
-- url     : https://prove2.me/theorems/de15d46d-fe58-505d-8af4-53d7c7df225a
-- title:
--   Result 9.10, Tier-1 build L2: the Esscher mgf on the negative half-line and its derivatives
-- statement:
--   Pure-analysis node L2 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. For a probability measure $\mu$ and $Y \ge 0$ a.e., the Esscher mgf $\tilde M(z) = \mathbb{E}[e^{zY}]$ is smooth on $(-\infty, 0)$ with $\tilde M^{(i)}(z) = \mathbb{E}[Y^i e^{zY}]$ there (differentiation under the expectation; the dominators $t^i e^{z t} \le (i/(e|z|))^i$ are constant near each interior point), $\tilde M(z) > 0$ for $z < 0$, and $\tilde M(0) = 1$. The Proved node `laplaceRegularity` (1474711e) is the first-order pattern donor.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_esscher_mgf :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hYsm : AEStronglyMeasurable Y μ),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) (Set.Iio 0) ∧
    (∀ i : ℕ, ∀ z : ℝ, z < 0 →
      iteratedDeriv i (fun z : ℝ => ∫ ω, Real.exp (z * Y ω) ∂μ) z =
        ∫ ω, (Y ω) ^ i * Real.exp (z * Y ω) ∂μ) ∧
    (∀ z : ℝ, z < 0 → 0 < ∫ ω, Real.exp (z * Y ω) ∂μ) ∧
    (∫ ω, Real.exp ((0 : ℝ) * Y ω) ∂μ) = 1 := by
  sorry

end Kyprianou.Ch09
