-- Prove2me | Theorems.hex_de.hex_79.Thm_UniformKIV_gaussian_norm_upper_tail
-- name    : UniformKIV.gaussian_norm_upper_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:07:52.140545+00:00
-- url     : https://prove2.me/theorems/de79f607-6700-5469-8fbc-8032ed34fbff
-- title:
--   Upper tail of the norm of a Hilbert-space Gaussian (Lemma C.5)
-- statement:
--   Let $Z$ be a centred Gaussian random element of a separable real Hilbert space $H$ with covariance operator $\Sigma$. Suppose that $\langle h,\Sigma h\rangle\le s^2\|h\|^2$ for all $h\in H$, with $s\ge0$, and that $E\|Z\|^2\le\tau$. Then for every $\eta\in(0,1)$, with probability at least $1-\eta$,
--
--   $$\|Z\|_H\ \le\ \sqrt\tau+\Big\{2+\sqrt{2\log(1/\eta)}\Big\}\,s .$$
--
--   This is the Gaussian concentration bound of Lemma C.5 of Singh and Vijaykumar ($\|Z\|\le(1+\sqrt{2\log(1/\eta)})\sqrt{E\|Z\|^2}$ with probability $1-\eta$), in the form that separates the second moment from the operator norm; taking $s^2=\tau\ge E\|Z\|^2$ (allowed since $\|\Sigma\|_{op}\le\operatorname{tr}\Sigma$) recovers the source up to the additive constant. It is used for the Gaussian tail $\|(I-\Pi_m)Z\|$ in Lemma B.6 and Proposition B.7.
--
--   **Formalization Note.** The second moment is a Bochner integral; Gaussian elements have finite second moments (Fernique), so the hypothesis is meaningful.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, https://arxiv.org/abs/2302.06578v1, Lemma C.5 (p. 38) and Lemma B.6 (Tail bound: Gaussian, p. 28).

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.gaussian_norm_upper_tail {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (C : E →L[ℝ] E) (hν : IsGaussianWithCov ν C)
    (s τ : ℝ) (hs : 0 ≤ s) (hC : ∀ h : E, ⟪h, C h⟫_ℝ ≤ s ^ 2 * ‖h‖ ^ 2)
    (hτ : ∫ z, ‖z‖ ^ 2 ∂ν ≤ τ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    (ν {z : E | Real.sqrt τ + (2 + Real.sqrt (2 * Real.log (1 / η))) * s < ‖z‖}).toReal ≤ η := by sorry
