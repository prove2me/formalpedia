-- Prove2me | Theorems.hex_e4.hex_59.Thm_FoundationsML_MultiClass_surrogate_consistency_implies_error_in_probability
-- name    : FoundationsML.MultiClass.surrogate_consistency_implies_error_in_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:23.105851+00:00
-- url     : https://prove2.me/theorems/e459a09c-a241-5bc0-93c8-732cba89e670
-- title:
--   $\mathbb E\,D_n\to0$ + uniform calibration $\Rightarrow$ excess classification error $\to0$ in probability (Zhang, Corollary 21)
-- statement:
--   This is the final implication of Corollary 21 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 5): "This implies that the classification error $\ell(\hat f)$ converges to the optimal Bayes error in probability." The theorem isolates the probabilistic part of that implication.
--
--   **Setting.** Let $(\Omega,\mu)$ be a probability space carrying the training samples. For each sample size $n$ and outcome $\omega$, let:
--
--   1. $D_n(\omega)\ge0$ be the excess surrogate risk of the estimator, $\mathbb E_{X,Y}\Psi_Y(\hat f(X))-\inf_{f\in B_\Omega}\mathbb E_{X,Y}\Psi_Y(f(X))$;
--   2. $e_n(\omega)\ge0$ be its excess classification error, $\ell(\hat f)-\ell^\ast$.
--
--   Assume:
--
--   - Each $D_n$ is integrable, and $\mathbb E_\mu D_n\to0$. This is the conclusion of Corollary 21.
--   - There is a uniform calibration: for every $\varepsilon>0$ there is $\delta>0$ such that $D_n(\omega)<\delta$ implies $e_n(\omega)<\varepsilon$, for all $n$ and $\omega$. For ISC formulations this is Theorem 3.
--
--   **Statement.** Then $e_n\to0$ in $\mu$-probability:
--   $$
--   \mu\{\omega:\ e_n(\omega)\ge\varepsilon\}\xrightarrow[n\to\infty]{}0\qquad\text{for every }\varepsilon>0 .
--   $$
--
--   **Formalization Note.** Convergence in probability is Mathlib's `TendstoInMeasure`, stated with the extended distance $\mathrm{edist}(e_n(\omega),0)$ and thresholds $\varepsilon\in(0,\infty]$; the case $\varepsilon=\infty$ is trivial. No measurability of $e_n$ is required.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1244, Corollary 21 (last sentence), combined with Theorem 3

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Filter Topology

theorem surrogate_consistency_implies_error_in_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e D : ℕ → Ω → ℝ) (he0 : ∀ n ω, 0 ≤ e n ω) (hD0 : ∀ n ω, 0 ≤ D n ω)
    (hDint : ∀ n, Integrable (D n) μ)
    (hED : Tendsto (fun n => ∫ ω, D n ω ∂μ) atTop (𝓝 0))
    (hcal : ∀ ε > 0, ∃ δ > 0, ∀ n ω, D n ω < δ → e n ω < ε) :
    TendstoInMeasure μ e atTop (fun _ => 0) := by sorry

end FoundationsML.MultiClass
