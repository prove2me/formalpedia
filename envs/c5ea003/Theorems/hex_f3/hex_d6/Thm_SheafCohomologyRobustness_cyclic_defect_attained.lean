-- Prove2me | Theorems.hex_f3.hex_d6.Thm_SheafCohomologyRobustness_cyclic_defect_attained
-- name    : SheafCohomologyRobustness.cyclic_defect_attained
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T02:36:47.970949+00:00
-- url     : https://prove2.me/theorems/f3d6f743-7c24-4a7c-8dcf-c9ef360eee71
-- title:
--   The bound is attained.
-- statement:
--   **The bound is attained.**  Subtracting the mean makes the holonomy vanish,
--   so there is a potential whose mismatch with `g` is *exactly* the constant
--   `|∑ᵢ gᵢ| / (n+1)` at every overlap — the harmonic representative of the class.
--
--   ```lean
--   theorem SheafCohomologyRobustness.cyclic_defect_attained(g : Fin (n + 1) → ℝ) :
--       ∃ f, ∀ i, |deltaCyc f i - g i| = |∑ j, g j| / ((n : ℝ) + 1) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/SheafCohomologyRobustness/CyclicHolonomy.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/SheafCohomologyRobustness/CyclicHolonomy.lean#L207

-- Thm stub generated from MachineLearning/SheafCohomologyRobustness/CyclicHolonomy.lean
import Mathlib
import Definitions.hex_fe.hex_8e.Def_MachineLearning_SheafCohomologyRobustness_Cohomology
import Definitions.hex_65.hex_72.Def_MachineLearning_SheafCohomologyRobustness_CyclicHolonomy
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Exact Computation of `H¹` of the Loop Nerve, and the Quantitative Defect Theorem

`SheafCohomologyRobustness.Cohomology` proved that the cyclic (loop) nerve has
*nonvanishing* first cohomology, by exhibiting one non-coboundary.  This file
computes the cohomology **exactly** and extracts the resulting quantitative
certified-robustness statement.

Main results.

* `deltaCyc_of_sum_zero` / `isCoboundary_iff_holonomy_zero` — a cyclic overlap
  discrepancy `g` glues **iff** its holonomy `∑ᵢ gᵢ` vanishes.  Together with
  `Cohomology.deltaCyc_sum_zero` this identifies the coboundaries with the
  hyperplane `{∑ g = 0}`.
* `range_deltaCycL_eq_ker_holonomy` — the same statement as an equality of
  submodules, `range δ_cyc = ker(holonomy)`.
* `cyclicH1EquivReal`, `finrank_cyclicH1` — hence
  `H¹(loop nerve, ℝ) ≃ₗ[ℝ] ℝ` and `dim H¹ = 1`: the holonomy is a *complete*
  invariant of the cohomology class, so the loop nerve carries exactly one
  independent adversarial obstruction.
* `cyclic_defect_lower_bound` / `cyclic_defect_attained` /
  `cyclic_defect_isLeast` — the **quantitative defect theorem**: the best
  uniform approximation of `g` by a coboundary has error exactly
  `|∑ᵢ gᵢ| / (n+1)`.  Cohomology is thereby given a metric meaning: the size of
  the obstruction class is the unavoidable certificate mismatch.
* `holonomy_forces_certificate_gap` — consequently, a loop of `n+1` regions with
  holonomy `H` admits **no** global certificate assignment whose per-overlap
  mismatch is smaller than `|H| / (n+1)`: an explicit adversarial witness scale.

-- !-- Lab Notes -- !--
* Hypothesis (Hypothesizer): "`H¹` of a loop is one-dimensional, and its class
  has a *metric* meaning: the norm of the class equals the smallest achievable
  uniform certificate mismatch, `|holonomy|/(number of regions)`."
* Experiment (Experimenter): the potential `f k = ∑_{j < k} g j` works verbatim
  for the cyclic nerve *provided* the loop sum vanishes; the wrap-around index
  `n ↦ 0` is the only case needing the hypothesis, and it is exactly where the
  holonomy is consumed (`deltaCyc_of_sum_zero`, second branch).
* Analysis (Analyst): the lower bound `|∑ g| ≤ (n+1) ε` is a pure averaging /
  triangle-inequality argument, and it is *tight* because the constant cochain
  `(∑ g)/(n+1)` realises it — the extremal cochain is the harmonic (constant)
  representative of the class.  This is the discrete Hodge-theoretic statement:
  each class has a unique constant representative of minimal sup-norm.
* Critique (Critic): the defect statement is stated as `IsLeast`, so it is not
  an unattained infimum; both bounds are proved, and the `n = 0` corner case
  (single region, self-loop) is covered since `(n : ℝ) + 1 > 0` always.
* Synthesis (PI): with `GraphNervePoincare.discrete_poincare_lemma` (qualitative,
  arbitrary nerve) plus this file (quantitative, loop nerve) the cohomological
  robustness ledger is complete for `1`-dimensional nerves.
-/


open BigOperators Finset

open SheafCohomologyRobustness

variable {n : ℕ}

/-! ## §1. An explicit primitive for zero-holonomy cyclic cochains -/






/-! ## §2. `H¹` of the loop nerve is one-dimensional -/








/-! ## §3. The quantitative defect theorem -/

theorem SheafCohomologyRobustness.cyclic_defect_attained(g : Fin (n + 1) → ℝ) :
    ∃ f, ∀ i, |deltaCyc f i - g i| = |∑ j, g j| / ((n : ℝ) + 1) := by sorry
