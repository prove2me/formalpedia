-- Prove2me | Theorems.hex_e4.hex_40.Thm_BOLDSelect_Balance_bold_individual_balance_of_atomless_strict
-- name    : BOLDSelect.Balance.bold_individual_balance_of_atomless_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:31.382561+00:00
-- url     : https://prove2.me/theorems/e4404549-6664-54b8-b252-1c16003f4322
-- title:
--   Theorem 4 (individual balance) for continuous sampling distributions
-- statement:
--   Theorem 4 of the source (individual balance) for continuous sampling distributions.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with pairwise distinct means and a unique best alternative $x^*$. Suppose:
--
--   1. the standing parameter-space convention and Assumptions 1–3 of the source hold;
--   2. each derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, for every $q\in\Theta_z$, so that the solution of (10) is unique;
--   3. every $F_x$ is continuous ($F_x(\{c\})=0$ for all $c$), and the initial estimates are generic ($\theta^0_y\ne\mu_x$ for $x\ne y$).
--
--   Run BOLD (Figure 1) on independent samples. Then, almost surely, for all $y,z\ne x^*$,
--
--   $$
--   \lim_{n\to\infty}\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}=1 ,
--   $$
--
--   with $\Gamma^n_{x^*,x}$ the statistic (11). This is Theorem 4 of the source (p. 3375): BOLD satisfies the individual balance conditions (6) asymptotically.
--
--   **Formalization Note** Continuity of $F_x$ is formalised as atomlessness. Compared with the version under local non-degeneracy (`hReg`), that hypothesis is replaced by continuity of the sampling distributions, which is the setting in which the source says Assumption 3's pathological case has probability zero (p. 3374). Assumption 4 is not used.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 4 and proof discussion, p. 3375; discussion of Assumption 3, p. 3374 (continuous sampling distributions).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_individual_balance_of_atomless_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
