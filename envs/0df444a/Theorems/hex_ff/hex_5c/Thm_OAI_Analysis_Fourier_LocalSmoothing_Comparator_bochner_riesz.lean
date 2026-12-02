-- Prove2me | Theorems.hex_ff.hex_5c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_bochner_riesz
-- name    : OAI.Analysis.Fourier.LocalSmoothing.Comparator.bochner_riesz
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T08:37:08.574627+00:00
-- url     : https://prove2.me/theorems/ff5c92c7-7a97-5244-a71d-cc79da6acefe
-- title:
--   Theorem 10.1 — uniform Bochner–Riesz bounds
-- statement:
--   OpenAI, p. 32: “**Theorem 10.1** (Bochner–Riesz means). Let $n \geq 2$, $1 \leq p \leq \infty$, and put $\delta(p) = \max\{0, n|1/p - 1/2| - 1/2\}$. If $\alpha > \delta(p)$, then $\sup_{r>0} \|B^\alpha_r f\|_{L^p(\mathbb R^n)} \leq C_{n,p,\alpha} \|f\|_{L^p(\mathbb R^n)}$. In this range $B^\alpha_r f \to f$ in $L^p$ as $r \to \infty$ if $p < \infty$. If $2 \leq p < \infty$ and $\alpha > s_+(p)$, then $\|B^\alpha_* f\|_{L^p(\mathbb R^n)} \leq C_{n,p,\alpha} \|f\|_{L^p(\mathbb R^n)}$, and $B^\alpha_r f \to f$ almost everywhere as $r \to \infty$.” Here, p. 32: “The Bochner–Riesz mean $B^\alpha_r f$ has Fourier multiplier $(1 - |\xi|^2/r^2)^\alpha_+$; write $B^\alpha_* f = \sup_{r>0} |B^\alpha_r f|$.”, and $s_+(p) = \max\{0, (n-1)/2 - n/p\}$ (p. 1).
--
--   The statement: for every integer $n \geq 2$, every $p \in [1, \infty]$ and every real $\delta > \max\{n\,|1/p - 1/2| - 1/2,\, 0\}$ (with $1/\infty = 0$), there is $C > 0$ such that for every radius $R > 0$ and every complex-valued Schwartz function $f$ on $\mathbb R^n$, the mean $B^\delta_R f$ (`bochnerRiesz δ R f`) belongs to $L^p(\mathbb R^n)$ and
--   $$\|B^\delta_R f\|_{L^p(\mathbb R^n)} \leq C\,\|f\|_{L^p(\mathbb R^n)}.$$
--   Here $\delta$ and $R$ are the paper's order $\alpha$ and radius $r$.
--
--   *Formalization note.* Only the uniform bound (10.1) is stated, and only for Schwartz functions $f$, including at $p = \infty$: nothing is asserted for a general $f \in L^p$, and no extension of $B^\delta_R$ to $L^p$ is defined. The norm convergence $B^\alpha_r f \to f$, the maximal function $B^\alpha_* f$ with its estimate (10.2), and the almost everywhere convergence are not part of this statement.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release preprint, October 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf, p. 32, Theorem 10.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LocalSmoothing.lean (result family 079), Apache License 2.0

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

theorem bochner_riesz :
    ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
      max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (bochnerRiesz δ R f) p ∧
        eLpNorm (bochnerRiesz δ R f) p volume ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  sorry

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
