-- Prove2me | Theorems.hex_f0.hex_94.Thm_FoundationsML_MultiClass_empirical_error_deviation_true_margin_band_bound
-- name    : FoundationsML.MultiClass.empirical_error_deviation_true_margin_band_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:05.703209+00:00
-- url     : https://prove2.me/theorems/f0947592-1f68-4451-9cbb-d461c9e5c348
-- title:
--   Two-sided error deviation via the true margin band: $|P_n\{f\le0\}-P\{f\le0\}|\le\inf_\delta[P\{|f|\le\delta\}+\Delta_n(\mathcal F;\delta)]+t/\sqrt n$ (KP Thm 4)
-- statement:
--   This is the second bound of Theorem 4 of Koltchinskii and Panchenko. It is a two-sided bound on the deviation of the empirical error $P_n\{f\le0\}$ from the true error $P\{f\le0\}$, uniformly over the class, in terms of the true probability of the margin band $\{|f|\le\delta\}$ at the best scale $\delta$.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, $R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}|n^{-1}\sum_i\varepsilon_if(X_i)|$ its Rademacher complexity, and
--   $$
--   \Delta_n(\mathcal F;\delta)=\frac8\delta R_n(\mathcal F)+\Big(\frac{\log\log_2(2\delta^{-1})}n\Big)^{1/2}.
--   $$
--   Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal F:\ \big|P_n\{f\le0\}-P\{f\le0\}\big|>\inf_{\delta\in(0,1]}\Big[P\{|f|\le\delta\}+\Delta_n(\mathcal F;\delta)\Big]+\frac t{\sqrt n}\Big\}\le4e^{-2t^2}.
--   $$
--
--   With $H_f(\delta)=\delta P\{|f|\le\delta\}$ and the choice $\delta=H_f^{-1}(R_n(\mathcal F))\wedge1$, this yields the deviation bound $9R_n(\mathcal F)/\delta+\sqrt{\log\log_2(2/\delta)/n}+t/\sqrt n$. The bound is small for functions whose distribution puts little mass near the decision boundary.
--
--   **Formalization Note** $P_n\{f\le0\}$ is written as the average $n^{-1}\sum_i\mathbf 1\{f(X_i)\le0\}$. The infimum over $\delta\in(0,1]$ is `⨅` over the subtype `Set.Ioc 0 1`, and $\log_2$ is `Real.logb 2`. The class is a countable indexed family of measurable, uniformly bounded functions; the paper only assumes pointwise boundedness. The outer probability is the product measure $P^n$ of the event, with no measurability assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Theorem 4 (second bound) and the two 'similarly it can be shown' bounds preceding it, p. 9 (arXiv version); countable uniformly bounded classes of measurable functions

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem empirical_error_deviation_true_margin_band_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((P {x | |F j x| ≤ δ}).toReal +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
