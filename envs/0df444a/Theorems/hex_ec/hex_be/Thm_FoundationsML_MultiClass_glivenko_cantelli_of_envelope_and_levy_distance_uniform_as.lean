-- Prove2me | Theorems.hex_ec.hex_be.Thm_FoundationsML_MultiClass_glivenko_cantelli_of_envelope_and_levy_distance_uniform_as
-- name    : FoundationsML.MultiClass.glivenko_cantelli_of_envelope_and_levy_distance_uniform_as
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:07:45.935686+00:00
-- url     : https://prove2.me/theorems/ecbe517c-8ca6-457c-8cee-eecd950d95fd
-- title:
--   Integrable envelope and $\sup_f L(F_{n,f},F_f)\to0$ a.s. imply $\mathcal F\in GC(P)$ (KP Thm 8, (ii)$\Rightarrow$(i))
-- statement:
--   This is the implication (ii) $\Rightarrow$ (i) of Theorem 8 of Koltchinskii and Panchenko, for countable classes: uniform almost sure convergence of the empirical distribution functions in Lévy distance, together with an integrable envelope of the centred class, gives the Glivenko–Cantelli property.
--
--   Let $(S,\mathcal A,P)$ be a probability space and $\mathcal F=\{f_j:j\in\iota\}$ a countable family of measurable functions $S\to\mathbb R$. Let $X_1,X_2,\dots$ be i.i.d. with law $P$. For $f\in\mathcal F$ let
--   $$
--   F_f(y)=P\{f\le y\},\qquad F_{n,f}(y)=\frac1n\#\{i\le n:\ f(X_i)\le y\}
--   $$
--   be the true and the empirical distribution functions of $f$. Let
--   $$
--   L(G,H)=\inf\{\varepsilon>0:\ G(y)\le H(y+\varepsilon)+\varepsilon\ \text{and}\ H(y)\le G(y+\varepsilon)+\varepsilon\ \text{for all }y\}
--   $$
--   be the Lévy distance. Assume that the centred class $\mathcal F^{(c)}=\{f-Pf:f\in\mathcal F\}$ has a $P$-integrable envelope: there is a measurable $E$ with $\int E\,dP<\infty$ and $|f(x)-Pf|\le E(x)$ for all $f\in\mathcal F$ and $x\in S$. If
--   $$
--   \sup_{f\in\mathcal F}L(F_{n,f},F_f)\to0\quad\text{almost surely},
--   $$
--   then $\mathcal F$ is a Glivenko–Cantelli class:
--   $$
--   \sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^nf(X_i)-Pf\Big|\to0\quad\text{almost surely}.
--   $$
--
--   Together with Theorem 7, this shows that for classes with an integrable envelope, uniform convergence of the empirical margin distributions in Lévy distance is equivalent to the Glivenko–Cantelli property.
--
--   **Formalization Note** The sample is the coordinate process under the infinite product measure `Measure.infinitePi`, and $P_n f$ uses the first $n$ coordinates. Each $f\in\mathcal F$ is integrable, since $|f|\le E+|Pf|$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 4, Theorem 8 implication (ii)=>(i) and its proof via Theorem 7 and truncation, pp. 18-20 (arXiv version); countable class

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem glivenko_cantelli_of_envelope_and_levy_distance_uniform_as {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (E : S → ℝ) (hEm : Measurable E) (hEi : Integrable E P)
    (hE : ∀ j x, |F j x - ∫ y, F j y ∂P| ≤ E x) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) →
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0) := by sorry

end FoundationsML.MultiClass
