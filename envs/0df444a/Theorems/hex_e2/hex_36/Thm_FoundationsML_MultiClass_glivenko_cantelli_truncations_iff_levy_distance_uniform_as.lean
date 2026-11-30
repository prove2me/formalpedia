-- Prove2me | Theorems.hex_e2.hex_36.Thm_FoundationsML_MultiClass_glivenko_cantelli_truncations_iff_levy_distance_uniform_as
-- name    : FoundationsML.MultiClass.glivenko_cantelli_truncations_iff_levy_distance_uniform_as
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:49:42.875217+00:00
-- url     : https://prove2.me/theorems/e2364685-d3b8-545d-96bf-cf86be8b5221
-- title:
--   Under (4.1): $\mathcal F_M\in GC(P)\ \forall M$ iff $\sup_f L(F_{n,f},F_f)\to0$ a.s. (Koltchinskii–Panchenko, Thm 7)
-- statement:
--   This is Theorem 7 of Koltchinskii and Panchenko for countable classes: under a uniform tightness condition, the truncated classes are Glivenko–Cantelli exactly when the empirical distribution functions of all members converge to the true ones in Lévy distance, uniformly over the class, almost surely.
--
--   Let $(S,\mathcal A,P)$ be a probability space and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions $f_j:S\to\mathbb R$. For $M>0$ let $f_M=\max(-M,\min(M,f))$ be the truncation of $f$ at level $M$, and $\mathcal F_M=\{f_M: f\in\mathcal F\}$. Let $X_1,X_2,\dots$ be i.i.d. with law $P$, $P_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$, $F_f(y)=P\{f\le y\}$, $F_{n,f}(y)=P_n\{f\le y\}$, and let
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}
--   $$
--   be the Lévy distance. Suppose that (4.1) holds:
--   $$
--   \lim_{M\to\infty}\sup_{f\in\mathcal F}P\{|f|\ge M\}=0 .
--   $$
--   Then the following are equivalent:
--
--   1. $\mathcal F_M\in GC(P)$ for every $M>0$, that is, $\|P_n-P\|_{\mathcal F_M}\to0$ almost surely;
--   2. $\sup_{f\in\mathcal F}L(F_{n,f},F_f)\to0$ almost surely as $n\to\infty$.
--
--   The theorem says that, for uniformly tight classes, convergence of margin distributions in Lévy distance is equivalent to the Glivenko–Cantelli property of the truncated classes. This is the property that makes empirical margin distributions consistent estimates of the true ones.
--
--   **Formalization Note** The class is indexed by a countable type, so all suprema are measurable. The i.i.d. sequence is modeled by `Measure.infinitePi`, and $P_n$ uses the first $n$ coordinates. Condition (4.1) is stated as convergence to $0$, as $K\to\infty$ through the reals, of $\sup_fP\{|f|\ge K\}$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, Section 4, Theorem 7 (p. 17) with condition (4.1), proof pp. 18-19 ((4.6), (4.7)); countable classes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem glivenko_cantelli_truncations_iff_levy_distance_uniform_as {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (h41 : Tendsto (fun K : ℝ => ⨆ j : ι, (P {x | K ≤ |F j x|}).toReal) atTop (𝓝 0)) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ M : ℝ, 0 < M → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, max (-M) (min M (F j (ω i))) -
          ∫ x, max (-M) (min M (F j x)) ∂P|) atTop (𝓝 0)) ↔
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) := by sorry

end FoundationsML.MultiClass
