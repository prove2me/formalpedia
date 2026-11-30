-- Prove2me | Theorems.hex_ee.hex_7b.Thm_FoundationsML_ModelSelection_leave_one_out_error_unbiased
-- name    : FoundationsML.ModelSelection.leave_one_out_error_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:06:07.806164+00:00
-- url     : https://prove2.me/theorems/ee7b194a-2751-5be6-aa40-41efa4d395ef
-- title:
--   Leave-one-out unbiasedness: $\mathbb E_{S\sim D^m}[\widehat R_{\rm LOO}]=\mathbb E_{S'\sim D^{m-1}}[R(h_{S'})]$
-- statement:
--   The leave-one-out error is an unbiased estimate of the generalization error (Section 4.5; Lemma 5.3).
--
--   Let $D$ be a distribution on the example space $\mathcal Z=\mathcal X\times\mathcal Y$, and let $k\ge0$ and $m=k+1$. A learning algorithm trained on a sample $S'\in\mathcal Z^{k}$ returns a hypothesis $h_{S'}$. Let $g(S',z)\in[0,1]$ denote its loss at the example $z$, for instance $g(S',(x,y))=1_{h_{S'}(x)\ne y}$, and assume $g$ is jointly measurable. For a sample $S=(z_1,\dots,z_m)$, the leave-one-out error is
--   $$\widehat R_{\rm LOO}(S)=\frac1m\sum_{i=1}^m g\big(S\setminus\{z_i\},\,z_i\big),$$
--   where $S\setminus\{z_i\}\in\mathcal Z^{m-1}$ is the sample with its $i$-th point removed. Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\big[\widehat R_{\rm LOO}(S)\big]=\mathop{\mathbb E}_{S'\sim D^{m-1}}\big[R(h_{S'})\big],\qquad R(h_{S'})=\mathop{\mathbb E}_{z\sim D}\,g(S',z).$$
--
--   Section 4.5 introduces leave-one-out cross-validation as the case $n=m$ of $n$-fold cross-validation and notes that the average leave-one-out error is an (approximately) unbiased estimate of the average error of the algorithm. The identity above makes this precise. Chapter 5 states it as Lemma 5.3, Eq. (5.20).
--
--   **Formalization Note** `Fin.removeNth i S` is the sample with its $i$-th point removed. The loss $g$ takes the training sample and the test point as separate arguments, and the expectations are Bochner integrals.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (p. 72, leave-one-out cross-validation) and Lemma 5.3, Eq. (5.20) (p. 86)

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The average leave-one-out error is an unbiased estimate of the average generalization error
on samples of one point fewer (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.5, p. 72, proved as Lemma 5.3, p. 86, Eq. (5.20)): if
`g S' z ∈ [0,1]` is the loss at the point `z` of the hypothesis trained on `S'` (jointly
measurable), then for samples of size `m = k + 1`,
`E_{S∼D^m}[(1/m) Σ_i g(S ∖ {z_i}, z_i)] = E_{S'∼D^{m−1}}[E_{z∼D} g(S', z)]`. -/
theorem leave_one_out_error_unbiased {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k : ℕ) (g : (Fin k → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ S, (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), g (Fin.removeNth i S) (S i)
        ∂(Measure.pi fun _ : Fin (k + 1) => D) =
      ∫ S', (∫ z, g S' z ∂D) ∂(Measure.pi fun _ : Fin k => D) := by sorry

end FoundationsML.ModelSelection
