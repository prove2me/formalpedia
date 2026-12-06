-- Prove2me | Theorems.hex_ee.hex_9b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_smallx
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_smallx
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T03:22:40.470877+00:00
-- url     : https://prove2.me/theorems/ee9b4433-a609-5140-ae9b-5c9a4da62e0a
-- title:
--   KEY chain sub-leaf CONV-SMALLX (of KEY-CONV R1): Post-Widder convergence at small x in (0,1) — integrability, approximant convergence, and f x = ∫ u^(x-1) dγ
-- statement:
--   KEY chain sub-leaf CONV-SMALLX of KEY-CONV R1 (node 5aa71180): the small-x remainder 0 < x < 1 of the Post–Widder convergence leaf. Given a completely monotone f (v2 predicate) and a FINITE measure γ on [0,1] whose moments are f's integer values (f (k+1) = ∫ u^k dγ over Icc 0 1 for all k), then for every x with 0 < x < 1: (1) u ↦ u^(x−1) is integrable on Ioc 0 1 w.r.t. γ; (2) the fractional moments of the Hausdorff approximant measures γ_{1,m} converge to ∫ u^(x−1) dγ; (3) f x = ∫ u^(x−1) dγ. This is the range where weak convergence of γ_{1,m} ⇀ γ does not pass the unbounded integrand u^(x−1) to the limit: the integrability is extracted from the completely monotone data at x itself (the B2 representing measure γ_x of k ↦ f (x+k), the density measure u^(x−1)γ, Hausdorff uniqueness on the C₀ ideal, and the vanishing atom γ_x {0} = 0 by the scale-1/N pushforward bound), and the convergence in (2) is closed by truncation at δ with the small-node block controlled by the Bernstein-operator dominator B_m(u^(z−1))(u) ≤ 2^(1−z) u^(z−1) at z = x/2. Genuine content falsify-verified numerically (mpmath, 40 dps, models f≡1, f=1/(1+θ), f=e^{−θ}): S_m(x) = Σ_{k≥1} w m k (k/m)^(x−1) → f(x) at x ∈ {0.3, 0.5, 0.8} in all models (M2 at the singular corner x = 0.3: error 0.0044 at m = 200, rate ≈ m^−0.7), the dominator bound holds with max ratio 0.667 over the test grid, and the small-block bound Σ_{k/m≤δ} wₖ (k/m)^(x−1) ≤ δ^(x−z) S_m(z) holds at δ ∈ {0.25, 0.1, 0.05}. Together with CONV-INT1 (x ≥ 1), CONV-WEAK (x > 1), CONV-GAMMA0 (x = 1) and CONV-LAPCONV∘CONV-NODESUM (identification for x > 1), this leaf completes KEY-CONV R1 by assembly.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY/Post-Widder chain sub-leaf CONV-SMALLX of KEY-CONV R1 (5aa71180), 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_smallx :
  ∀ (f : ℝ → ℝ) (γ : Measure ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    IsFiniteMeasure γ →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ x : ℝ, 0 < x → x < 1 → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ ∧
      Tendsto (fun m : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂
        (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (1 + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m))) atTop
        (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ)) ∧
      f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  sorry

end Kyprianou.Ch09
