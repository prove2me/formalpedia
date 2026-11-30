-- Prove2me | Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise
-- name    : FoundationsML.ModelSelection.binary_uniform_deviation_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:05:05.926106+00:00
-- url     : https://prove2.me/theorems/e4489e32-13d0-4f06-8aa7-cc35cefb8a5e
-- title:
--   Binary Rademacher generalization bound (Thm 3.5) for pointwise-separable classes
-- statement:
--   Generalization bound for binary classification via Rademacher complexity (Theorem 3.5 / Eq. (3.17)), for a pointwise-separable hypothesis set.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c : X \to \{-1,+1\}$ be a measurable target concept, and let $H$ be a nonempty set of measurable hypotheses $h : X \to \{-1,+1\}$. Assume $H$ is **pointwise separable**: there is a countable subset $H_0 \subseteq H$ such that every $h \in H$ is the pointwise limit of a sequence $(h_n)$ in $H_0$, i.e. $h_n(x) \to h(x)$ for every $x \in X$. Write $R(h) = \Pr_{x\sim D}[h(x) \ne c(x)]$ for the generalization error, $\widehat R_S(h) = \frac1m |\{i : h(x_i) \ne c(x_i)\}|$ for the empirical error on a sample $S = (x_1,\dots,x_m)$, and $\mathfrak R_m(H) = \mathbb E_{S\sim D^m}\big[\mathbb E_\sigma \sup_{h\in H} \frac1m\sum_i \sigma_i h(x_i)\big]$ for the Rademacher complexity of $H$.
--
--   Then for every $m \ge 1$ and $\delta \in (0,1)$, the event
--   $$\forall h \in H:\quad R(h) \le \widehat R_S(h) + \mathfrak R_m(H) + \sqrt{\frac{\log(1/\delta)}{2m}}$$
--   is measurable and has probability at least $1-\delta$ over the draw of $S \sim D^m$.
--
--   This is the binary-classification bound that Theorem 4.2 (SRM) applies to each $H_k$ of a nested family; the pointwise-separability hypothesis is the standard condition that makes the supremum over $H$ measurable (it replaces the book's implicit measurability assumption on the uniform deviation $\sup_{h\in H} R(h)-\widehat R_S(h)$, which the hypotheses of the platform's Theorem 4.2 do not provide).
--
--   **Formalization Note.** The conclusion is stated as a conjunction: measurability of the good event, and the probability bound written with `toReal`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 3, Theorem 3.5 / Eq. (3.17), p. 33 (binary version of Theorem 3.3); used in the proof of Theorem 4.2, p. 66

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 3.5 / Corollary 3.4 form (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., MIT Press 2018, p. 33, Eq. (3.17)) for a `{−1,+1}`-valued hypothesis set `H`
that is pointwise separable: with probability at least `1 − δ` over `S ∼ D^m`, every `h ∈ H`
satisfies `R(h) ≤ R̂_S(h) + R_m(H) + sqrt(log(1/δ)/(2m))`; the good event is measurable. -/
theorem binary_uniform_deviation_pointwise {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
