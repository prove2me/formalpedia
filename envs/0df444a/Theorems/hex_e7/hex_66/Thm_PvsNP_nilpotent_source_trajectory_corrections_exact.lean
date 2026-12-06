-- Prove2me | Theorems.hex_e7.hex_66.Thm_PvsNP_nilpotent_source_trajectory_corrections_exact
-- name    : PvsNP.nilpotent_source_trajectory_corrections_exact
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:36:33.486571+00:00
-- url     : https://prove2.me/theorems/e766c929-8862-51bf-894a-b7dc79c3508d
-- title:
--   Nilpotent source corrections reconstruct a trajectory in bounded depth
-- statement:
--   Consider an additive evolution with a state-dependent source and a filtration by additive subgroups. The linear part preserves every level. The source is at level one and improves congruence by one level. Starting from the homogeneous evolution, each correction recomputes the linear response with forcing evaluated on the preceding correction. After depth d, the error belongs to level d+1 at every time. If that level is zero, the entire trajectory is exact.
-- source:
--   Filtration proof for a state-dependent source under a fixed linear evolution

import Mathlib

set_option autoImplicit false

theorem PvsNP.nilpotent_source_trajectory_corrections_exact {M : Type} [AddCommGroup M]
    (linear : M →+ M) (initial : M) (source : ℕ → M → M)
    (level : ℕ → AddSubgroup M)
    (linear_preserves : ∀ i x, x ∈ level i → linear x ∈ level i)
    (small : ∀ time x, source time x ∈ level 1)
    (improves : ∀ time i x y, x - y ∈ level i →
      source time x - source time y ∈ level (i + 1))
    (actual : ℕ → M) (correction : ℕ → ℕ → M)
    (actual_initial : actual 0 = initial)
    (actual_step : ∀ time, actual (time + 1) = linear (actual time) + source time (actual time))
    (correction_initial : ∀ depth, correction depth 0 = initial)
    (zero_step : ∀ time, correction 0 (time + 1) = linear (correction 0 time))
    (correction_step : ∀ depth time, correction (depth + 1) (time + 1) =
      linear (correction (depth + 1) time) + source time (correction depth time)) :
    ∀ depth, (∀ time, actual time - correction depth time ∈ level (depth + 1)) ∧
      (level (depth + 1) = ⊥ → actual = correction depth) := by sorry
