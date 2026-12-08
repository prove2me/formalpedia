-- Prove2me | Theorems.hex_f5.hex_56.Thm_BOLDSelect_Balance_bold_same_order_poisson_ae
-- name    : BOLDSelect.Balance.bold_same_order_poisson_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:45:18.347393+00:00
-- url     : https://prove2.me/theorems/f5564d85-781c-5289-a682-e0c5180323e7
-- title:
--   Poisson BOLD: almost surely, a consistent run allocates samples of the same order (Theorem 2)
-- statement:
--   Theorem 2 of the paper for Poisson outputs, almost surely on the event that BOLD is consistent: all sample sizes are of the same order.
--
--   Let there be $M>2$ alternatives with Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$, with distinct true means $\mu_x>0$. Let $\{W^k_x\}$ be independent observations, $W^k_x$ distributed as Poisson with mean $\mu_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on these observations, from an arbitrary initial vector $\theta^0$. Then, almost surely, if $N^n_x\to\infty$ for every $x$, we have for all $x,y$
--
--   $$
--   \limsup_{n\to\infty}\frac{N^n_x}{N^n_y}<\infty .
--   $$
--
--   By `bold_poisson_inconsistent_with_positive_probability`, consistency itself fails with positive probability for this family, so the premise cannot be dropped.
--
--   **Formalization Note** Ratios of counts are taken in $[0,\infty]$. The observations are an `ObsArray` with laws `Fam x (μ x)`. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, Theorem 2, p. 3374; Figure 1 (BOLD algorithm), p. 3372; Poisson family, conditioned on consistency (Theorem 1, p. 3374)

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_same_order_poisson_ae
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∀ x y : Fin M, limsup (fun n => (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
        (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤ := by sorry

end BOLDSelect.Balance
