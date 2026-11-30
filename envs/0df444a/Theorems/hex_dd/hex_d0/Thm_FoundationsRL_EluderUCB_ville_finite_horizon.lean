-- Prove2me | Theorems.hex_dd.hex_d0.Thm_FoundationsRL_EluderUCB_ville_finite_horizon
-- name    : FoundationsRL.EluderUCB.ville_finite_horizon
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:26.045233+00:00
-- url     : https://prove2.me/theorems/ddd01ded-ae6d-481e-aac0-e079403acd75
-- title:
--   Finite-horizon Ville inequality for exponential supermartingale increments
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal H_t)_{t\ge0}$, let $T\in\mathbb N$ and let $Z_1,\dots,Z_T$ be real random variables with $Z_t$ measurable with respect to $\mathcal H_t$. Assume each increment satisfies the one-step supermartingale condition
--   $$\mathbb E\bigl[G\,e^{Z_t}\bigr]\le\mathbb E[G]\qquad\text{for every }\mathcal H_{t-1}\text{-measurable }G:\Omega\to[0,\infty],\ t\in[T].$$
--   Then for every $c\in\mathbb R$,
--   $$P\Bigl(\exists\,\tau\in\{1,\dots,T+1\}:\ \sum_{t=1}^{\tau-1}Z_t\ge c\Bigr)\le e^{-c}.$$
--
--   This is the finite-horizon form of Ville's maximal inequality for the nonnegative supermartingale $\exp(\sum_{t<\tau}Z_t)$. It is what makes the least-squares confidence sets of Lemma 10 valid uniformly over all rounds, without a union bound over time.
--
--   **Formalization Note.** The probability is the outer measure of the event, and the expectations are lower Lebesgue integrals of $[0,\infty]$-valued functions, so no integrability assumption is needed.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, proof of Lemma 10, p. 41 (the maximal inequality behind the time-uniform confidence sets); Ville's inequality for nonnegative supermartingales.

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.EluderUCB

theorem ville_finite_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ) (T : ℕ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ t ∈ Finset.Icc 1 T, Measurable[𝓗 t] (Z t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ G : Ω → ℝ≥0∞, Measurable[𝓗 (t - 1)] G →
      ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (Z t ω)) ∂P ≤ ∫⁻ ω, G ω ∂P)
    (c : ℝ) :
    P {ω | ∃ τ ∈ Finset.Icc 1 (T + 1), c ≤ ∑ t ∈ Finset.Ico 1 τ, Z t ω} ≤
      ENNReal.ofReal (Real.exp (-c)) := by sorry

end FoundationsRL.EluderUCB
