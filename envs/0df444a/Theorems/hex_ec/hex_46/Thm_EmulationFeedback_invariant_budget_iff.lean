-- Prove2me | Theorems.hex_ec.hex_46.Thm_EmulationFeedback_invariant_budget_iff
-- name    : EmulationFeedback.invariant_budget_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:14.734967+00:00
-- url     : https://prove2.me/theorems/ec46569e-907f-5b30-bcdc-410a5bfb7fc7
-- title:
--   A necessary and sufficient invariant error budget for sensorimotor feedback
-- statement:
--   With nonnegative constants $a,b,c,\delta,\eta,R$, consider all nonnegative state and input discrepancy sequences satisfying $u_t\le c x_t+\eta$ and $x_{t+1}\le a x_t+b u_t+\delta$. Every such pair starting with $x_0\le R$ stays within $x_t\le R$ for all times if and only if $(a+bc)R+\delta+b\eta\le R$. Necessity concerns the entire class defined by these inequalities.
-- source:
--   Original scalar comparison exercise. Context: A. Girard & G. J. Pappas, Approximation Metrics for Discrete and Continuous Systems (2007), §§II–III, https://doi.org/10.1109/TAC.2007.895849 ; embodied simulation: S. Wang-Chen et al., https://doi.org/10.1038/s41592-024-02497-y .

import Mathlib.Data.Real.Basic

namespace EmulationFeedback
theorem invariant_budget_iff (a b c δ η R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hR : 0 ≤ R) :
    (∀ x u : Nat → ℝ, (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ u t) → x 0 ≤ R →
      (∀ t, u t ≤ c * x t + η) →
      (∀ t, x (t+1) ≤ a * x t + b * u t + δ) →
      ∀ t, x t ≤ R) ↔
    (a + b * c) * R + (δ + b * η) ≤ R := by sorry
end EmulationFeedback
