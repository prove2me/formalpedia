-- Prove2me | Theorems.hex_e5.hex_82.Thm_FoundationsML_MultiClass_margin_bound_multiclass_uniform_rho_measurable_suprema
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_uniform_rho_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:09:41.7294+00:00
-- url     : https://prove2.me/theorems/e5825dad-6035-5a4d-9eb0-8852580e7bb8
-- title:
--   Multi-class margin bound uniform over $\rho\in(0,r]$ (measurable suprema)
-- statement:
--   This is the margin-uniform version of the multi-class margin bound: the remark after Theorem 9.2, proved as in Theorem 5.9. It holds under the book's standing assumption that suprema over function classes are measurable.
--
--   Let $D$ be a distribution on $\mathcal X$, $f:\mathcal X\to\mathcal Y=\{1,\dots,k\}$ ($k\ge2$) a measurable target labeling, and $H\subseteq\mathbb R^{\mathcal X\times\mathcal Y}$ a bounded hypothesis set with measurable sections $h(\cdot,y)$. Let $m\ge1$ and fix $r>0$. Assume $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$ is measurable. For every $\rho\in(0,r]$, with $L^\rho_h(x)=\Phi_\rho(\rho_h(x,f(x)))$, assume the following suprema over $h\in H$ are measurable functions of the samples:
--
--   1. $S\mapsto\sup_{h}\bigl(\mathbb E_D[L^\rho_h]-\widehat R_{S,\rho}(h)\bigr)$;
--   2. $(S,S')\mapsto\sup_h\frac1m\sum_i\bigl(L^\rho_h(x_i')-L^\rho_h(x_i)\bigr)$;
--   3. for each $\sigma\in\{\pm1\}^m$, $S\mapsto\sup_h\frac1m\sum_i\sigma_iL^\rho_h(x_i)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, the following holds simultaneously for all $h\in H$ and all $\rho\in(0,r]$:
--   $$
--   R(h)\le\widehat R_{S,\rho}(h)+\frac{8k}{\rho}\,\mathfrak R_m(\Pi_1(H))+\sqrt{\frac{\log\log_2\frac{2r}{\rho}}{m}}+\sqrt{\frac{\log\frac2\delta}{2m}} .
--   $$
--
--   The book (p. 219) says that the bounds of Theorem 9.2 "can be generalized to hold uniformly for all $\rho>0$ at the cost of an additional term $\sqrt{(\log\log_2(2/\rho))/m}$, as in theorem 5.9". As in Theorem 5.9 (5.41), where the coefficient $2/\rho$ of Theorem 5.8 becomes $4/\rho$, the coefficient $4k/\rho$ of (9.10) becomes $8k/\rho$. The reason is that the bound for the dyadic margin $\rho_j=r/2^j$ is applied to every $\rho\in(\rho_j,2\rho_j]$. The case $r=1$ is the book's statement. The result lets the margin $\rho$ be chosen after seeing the sample.
--
--   **Formalization Note** $\log_2$ is `Real.logb 2`. The measurability hypotheses are required only for $\rho\in(0,r]$. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), remark after Theorem 9.2, p. 219, proved as Theorem 5.9 (5.41), pp. 95-96, from Theorem 9.2 (9.10), p. 217; measurability per footnote 3, p. 30

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem margin_bound_multiclass_uniform_rho_measurable_suprema
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (r : ℝ) (hr : 0 < r)
    (hΦ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun Z : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, ∀ ρ ∈ Set.Ioc (0 : ℝ) r, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (8 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal
 := by sorry

end FoundationsML.MultiClass
