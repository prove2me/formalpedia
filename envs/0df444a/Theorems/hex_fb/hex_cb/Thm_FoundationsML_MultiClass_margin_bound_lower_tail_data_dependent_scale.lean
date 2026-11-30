-- Prove2me | Theorems.hex_fb.hex_cb.Thm_FoundationsML_MultiClass_margin_bound_lower_tail_data_dependent_scale
-- name    : FoundationsML.MultiClass.margin_bound_lower_tail_data_dependent_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:44.558134+00:00
-- url     : https://prove2.me/theorems/fbcb8306-be65-5865-b93e-646d87ba1b97
-- title:
--   Lower margin bound uniform over $\delta\in(0,1]$: $P\{f\le0\}\ge P_n\varphi(f/\delta)-\frac{8L}{\delta}R_n(\mathcal F)-\sqrt{\log\log_2(2/\delta)/n}-t/\sqrt n$ (KP Thm 3)
-- statement:
--   This is Theorem 3 of Koltchinskii and Panchenko, the lower-tail counterpart of their margin bound (Theorem 2). With high probability, the misclassification probability $P\{f\le0\}$ of every function of the class is at least the empirical margin cost at any scale $\delta$, minus a complexity penalty.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and
--   $$
--   R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i)\Big|
--   $$
--   its Rademacher complexity. Let $\varphi:\mathbb R\to\mathbb R$ be nonincreasing, Lipschitz with constant $L(\varphi)$, and $\varphi\le\mathbf 1_{(-\infty,0]}$. Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}<\sup_{\delta\in(0,1]}\Big[P_n\varphi\big(\tfrac f\delta\big)-\frac{8L(\varphi)}\delta R_n(\mathcal F)-\Big(\frac{\log\log_2(2\delta^{-1})}n\Big)^{1/2}\Big]-\frac t{\sqrt n}\Big\}\le2e^{-2t^2}.
--   $$
--
--   Together with Theorem 2, this gives two-sided control of $P\{f\le0\}$ by the empirical margin distribution. For example, taking $\varphi=1$ on $(-\infty,-1]$, $\varphi=0$ on $[0,\infty)$ and linear in between yields
--   $$
--   P\{f\le0\}\ge P_n\{f\le0\}-\inf_\delta\big[P_n\{-\delta<f\le0\}+\Delta_n(\mathcal F;\delta)\big]-t/\sqrt n,
--   $$
--   which leads to Theorem 4 of the paper.
--
--   **Formalization Note** The supremum over $\delta\in(0,1]$ is `⨆` over the subtype `Set.Ioc 0 1`, and $\log_2$ is `Real.logb 2`. As in the paper's preceding discussion, $\varphi$ is assumed nonincreasing in addition to $\varphi\le\mathbf 1_{(-\infty,0]}$ and the Lipschitz condition. The class is a countable indexed family $(F_j)_{j\in\iota}$ of measurable, uniformly bounded functions. The expectation over signs is an average over the $2^n$ sign vectors, and the outer probability is the product measure $P^n$ of the event, with no measurability assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Theorem 3, p. 8 (arXiv version); proof mirrors Theorems 1-2; stated for countable uniformly bounded classes of measurable functions and nonincreasing phi

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem margin_bound_lower_tail_data_dependent_scale {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hup : ∀ x, φ x ≤ Set.indicator (Set.Iic (0 : ℝ)) 1 x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal <
        (⨆ d : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / d) - 8 * L / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n))) - t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
