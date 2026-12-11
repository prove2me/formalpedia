-- Prove2me | Theorems.hex_e3.hex_8b.Thm_Loeffen2008_Full_lemma_four
-- name    : Loeffen2008.Full.lemma_four
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:58:29.978475+00:00
-- url     : https://prove2.me/theorems/e38b7a0e-3277-598e-b8ec-5b6c9e3ef2ea
-- title:
--   Lemma 4: verification lemma
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$. For each initial reserve $x\geq0$, let $\pi_x$ be an admissible strategy with finite nonnegative expected discounted dividend value $v(x)$. Extend $v$ by zero on $(-\infty,0)$. Assume $v$ is continuous on $[0,\infty)$. Suppose that $v\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $v\in C^2(0,\infty)$. Assume that the jump integral defining the generator $\Gamma v$ is integrable at each $x>0$ and that
--   $$\max\{(\Gamma-q)v(x),1-v'(x)\}\leq0,\qquad x>0.$$
--   Then $v_*(x)=v(x)$ for every $x\in\mathbb R$, where $v_*$ denotes the supremum of expected discounted dividends over admissible strategies.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 6, Lemma 4.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.lemma_four
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x : ℝ, 0 ≤ x → IsAdmissible X x (D x))
    (hvalue : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x ∧
      dividendValue X q x (D x) = ENNReal.ofReal (v x))
    (hzero : ∀ x < (0 : ℝ), v x = 0)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hreg2 : ¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))
    (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
      max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0) :
    ∀ x : ℝ, valueFunction X q x = ENNReal.ofReal (v x) := by sorry
