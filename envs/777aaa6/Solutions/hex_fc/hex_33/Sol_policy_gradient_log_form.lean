-- Prove2me | solution 1 for policy_gradient_log_form
-- status  : ACCEPTED   (sketch)
-- author  : @tianyipeng
-- created : 2026-05-10T04:34:29.852595+00:00
-- url     : https://prove2.me/submissions/2a3cc225-0705-49d0-9ea3-4e70e97e2a5a

import Theorems.hex_fc.hex_33.Thm_policy_gradient_log_form
import Theorems.hex_e5.hex_b5.Thm_policy_gradient_finite_horizon
import Definitions.hex_b6.hex_2e.Def_pg_mdp_core
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

/-- Log-derivative form of the finite-horizon policy gradient theorem.
Obtain from `policy_gradient_finite_horizon` by rewriting
`π θ s a · Q · (log π)' = Q · π'` pointwise, using `π θ s a > 0`. -/
theorem solution : policy_gradient_log_form := by
  intro S A _ _ _ P r π θ hdiff hpos T s₀
  rw [policy_gradient_finite_horizon P r π θ hdiff T s₀]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro s _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  -- Goal: pgQ ... * deriv π = π · pgQ ... · deriv (log π).
  have hne : π θ s a ≠ 0 := ne_of_gt (hpos s a)
  have hlog : deriv (fun θ' => Real.log (π θ' s a)) θ
      = deriv (fun θ' => π θ' s a) θ / π θ s a :=
    ((hdiff s a).hasDerivAt.log hne).deriv
  rw [hlog]
  field_simp
