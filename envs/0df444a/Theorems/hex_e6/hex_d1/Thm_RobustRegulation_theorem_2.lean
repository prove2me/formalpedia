-- Prove2me | Theorems.hex_e6.hex_d1.Thm_RobustRegulation_theorem_2
-- name    : RobustRegulation.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:13.591307+00:00
-- url     : https://prove2.me/theorems/e6d1ff6e-9a8e-58ed-ac79-bae4605799a2
-- title:
--   Theorem 2 — positive selection gives the $\mu$ subsidy; negative selection gives the same floor
-- statement:
--   In the positive-externality main model with $\mu>0$: (a) under positive selection the unique robustly optimal allocation is $q_+^*(\theta)=D(c-\mu,\theta)$ and is implemented by the per-unit subsidy $\mu$; (b) under negative selection there is $\underline q\in[0,A]$ for which the unique optimum is exactly the unknown-selection optimum,
--   $$q_-^*(\theta)=q_0^*(\theta)=\max\{D(c,\theta),\underline q\}.$$
--   Both uniqueness claims are modulo $F$-null sets and both comparisons range over the entire implementable class.
--
--   Differences from the source:
--   - encoding: The source displays the max–min problem and uses the demand symbol D. → Infima are represented by greatest-lower-bound predicates and demand is constrained to be the unique linear-price maximizer.; reason: This avoids total-function default values while denoting the same mathematical objects.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
--   - encoding: M₊ and M₋ test against every bounded nondecreasing φ : Θ → ℝ (PDF p. 10). → The test functions are the bounded, measurable, coordinatewise nondecreasing φ on Θ.; reason: E_F[(m−μ)φ] presupposes measurability; every bounded nondecreasing φ is F-a.e. equal to a Borel nondecreasing one (F has a density), so the sets coincide.
-- source:
--   arXiv:2603.15832v2, Theorem 2, printed p. 15, PDF p. 16

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Theorem 2, printed p. 15 (PDF p. 16). -/
theorem theorem_2 (M : MainModel) (μ : ℝ) (hμ : 0 < μ) :
    let qplus : ReducedAllocation M := fun θ => M.demand (M.c - μ) θ
    UniquelyRobustlyOptimal M μ .positive .positive qplus ∧
    LinearPriceImplements M (M.c - μ) qplus ∧
    ∃ floor : ℝ, floor ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => max (M.demand M.c θ) floor
      UniquelyRobustlyOptimal M μ .positive .unknown q0 ∧
      UniquelyRobustlyOptimal M μ .positive .negative q0 := by sorry

end RobustRegulation
