-- Prove2me | Theorems.hex_e6.hex_00.Thm_CarbonPricingTraffic_section_3_2_perakis_factor
-- name    : CarbonPricingTraffic.section_3_2_perakis_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:14:50.169618+00:00
-- url     : https://prove2.me/theorems/e600e980-cc1e-5589-b350-e17d3503349d
-- title:
--   Perakis class: $\sigma\le R\le 4/(4-\gamma^2A)$ (resp. $\gamma^2A^2-2(A-1)$)
-- statement:
--   Fix constants $A\ge1$ (nonlinearity) and $\gamma\ge1$ (asymmetry). Let $\mathcal C_{A,\gamma}$ be the class (over all instances) of functions $c:\mathbb R^P_{\ge0}\to\mathbb R^P_{\ge0}$ with the following properties:
--   1. $c$ is continuously differentiable on $\mathbb R^P_{\ge0}$, with Jacobian $Jc$;
--   2. $v^\top Jc(x)\,v>0$ for every $x$ and every $v\ne0$;
--   3. $v^\top Jc(x)\,v\le A\cdot v^\top Jc(y)\,v$ for all $x,y,v$;
--   4. $\big(u^\top Jc(x)\,v\big)^2\le\gamma^2\,\big(u^\top Jc(x)\,u\big)\big(v^\top Jc(x)\,v\big)$ for all $x,u,v$.
--
--   Then the implementability factor of this class satisfies
--   $$
--   \sigma(\mathcal C_{A,\gamma})\;\le\;R(\mathcal C_{A,\gamma})\;\le\;\begin{cases}\dfrac{4}{4-\gamma^2A}, & \gamma^2\le 2/A,\\[2mm] \gamma^2A^2-2(A-1), & \text{otherwise.}\end{cases}
--   $$
--
--   This is the example the paper uses to illustrate that $\sigma(\mathcal C)$ inherits price-of-anarchy bounds: Perakis' bound for nonseparable, nonlinear, asymmetric travel time functions (Lemma 3.2) becomes, through Corollary 3.2, a bound on how much strictly feasible budgets must be relaxed for externalities from $\mathcal C_{A,\gamma}$.
--
--   **Formalization Note.** Condition 4 is the Cauchy–Schwarz form of the asymmetry condition $\|S(x)^{-1/2}Jc(x)S(x)^{-1/2}\|_2\le\gamma$, as in the formalization of Lemma 3.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2 and the following paragraph with Lemma 3.2 (p. 16)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Implementability factor of the Perakis class** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2 and Lemma 3.2, p. 16: "the
implementability factor `σ(C)` inherits most upper bounds on the PoA ... To exemplify this, Perakis
[44, Theorem 2.5] implicitly proved the following result"). For `A ≥ 1` (nonlinearity) and `γ ≥ 1`
(asymmetry), let `C_{A,γ}` be the class of functions `c : ℝ^P_{≥0} → ℝ^P_{≥0}` that are continuously
differentiable on `ℝ^P_{≥0}` with positive definite Jacobian `J c`, with
`v^⊤ J c(x) v ≤ A · v^⊤ J c(y) v` and `(u^⊤ J c(x) v)² ≤ γ² (u^⊤ J c(x) u)(v^⊤ J c(x) v)` (hypotheses
as in `lemma_3_2`). Then `σ(C_{A,γ}) ≤ R(C_{A,γ}) ≤ 4/(4 − γ²A)` if `γ² ≤ 2/A`, and
`≤ γ²A² − 2(A − 1)` otherwise. -/
theorem section_3_2_perakis_factor (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ) :
    implementabilityFactor (fun N c => (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip) ∧
      ∃ Jc : N.Flow → N.Flow →L[ℝ] N.Flow,
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
          HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x) ∧
        ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip} ∧
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 → 0 < ∑ ip, v ip * Jc x v ip) ∧
        (∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
          ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip) ∧
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
          (∑ ip, u ip * Jc x v ip) ^ 2 ≤
            γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip))) ≤
      ENNReal.ofReal (if γ ^ 2 ≤ 2 / A then 4 / (4 - γ ^ 2 * A) else γ ^ 2 * A ^ 2 - 2 * (A - 1)) := by sorry

end CarbonPricingTraffic
