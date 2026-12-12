-- Prove2me | Theorems.hex_e2.hex_97.Thm_SqueezeSense_lemma_9
-- name    : SqueezeSense.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:55.116015+00:00
-- url     : https://prove2.me/theorems/e2976fe6-24d0-5700-9e2f-025691d7e2e1
-- title:
--   Lemma 9 — total variation distance between one-dimensional Gaussians
-- statement:
--   Let $V>0$, $m_1,m_2\in\mathbb R$ and $t=|m_1-m_2|/(2\sqrt V)$. Then
--   $$\tfrac12\|\mathcal N[m_1,V]-\mathcal N[m_2,V]\|_1=2\int_0^{t}\mathcal N[0,1](x)\,\mathrm dx\qquad\text{(C12)},$$
--   $$\tfrac12\|\mathcal N[m_1,V]-\mathcal N[m_2,V]\|_1\le\frac{|m_1-m_2|}{\sqrt{2\pi V}}=\sqrt{\tfrac2\pi}\,t\qquad\text{(C13)},$$
--   $$\tfrac12\|\mathcal N[m_1,V]-\mathcal N[m_2,V]\|_1\le1-\Big(\tfrac16e^{-t^2}+\sqrt{\tfrac2\pi}\,\frac{e^{-t^2/2}}{t+1}\Big)\qquad\text{(C14)}.$$
--   These bounds give the single-experiment distinguishability used in Lemmas 31 and 41.
--
--   Differences from the source:
--   - reading: the remarks that (C13) is tight for t → 0 and (C14) for t → ∞ → not stated; reason: commentary, not clauses of the lemma
--   - encoding: V ∈ ℝ+, ½‖·‖₁ of the densities → V : ℝ≥0 with 0 < V; ½ ∫ |pdf₁ − pdf₂| (Bochner integral of an integrable function); reason: same quantity
-- source:
--   arXiv:2609.38678v1, Lemma 9, p. 28

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 9 (C12)–(C14): for `V > 0` and `m₁, m₂ ∈ ℝ`, with `t = |m₁ - m₂| / (2√V)`, the total
variation distance `½‖N[m₁, V] - N[m₂, V]‖₁` equals `2 ∫₀ᵗ N[0,1]`, is at most
`|m₁ - m₂|/√(2πV) = √(2/π) t`, and is at most `1 - (⅙ e^{-t²} + √(2/π) e^{-t²/2}/(t+1))`. -/
theorem lemma_9 (V : NNReal) (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| =
        2 * ∫ x in (0 : ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) ∧
      |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) =
        Real.sqrt (2 / Real.pi) * (|m₁ - m₂| / (2 * Real.sqrt V)) ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
            (|m₁ - m₂| / (2 * Real.sqrt V) + 1)) := by sorry

end SqueezeSense
