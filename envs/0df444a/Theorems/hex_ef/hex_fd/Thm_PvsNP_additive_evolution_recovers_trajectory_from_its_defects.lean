-- Prove2me | Theorems.hex_ef.hex_fd.Thm_PvsNP_additive_evolution_recovers_trajectory_from_its_defects
-- name    : PvsNP.additive_evolution_recovers_trajectory_from_its_defects
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:15.936955+00:00
-- url     : https://prove2.me/theorems/effdb1fa-c6aa-50f1-98b1-8c88d99f3bc9
-- title:
--   An additive reference evolution reconstructs a trajectory from its defects
-- statement:
--   For an additive group and a fixed additive endomorphism, define the time-zero source as the initial state and each later source as the difference between the actual next state and the predicted reference state. At any time the actual state is the sum of all earlier sources, each propagated by the appropriate power of the reference endomorphism.
-- source:
--   Discrete inhomogeneous linear evolution, applied to a fixed cellular reference kernel.

import Mathlib

open scoped BigOperators

theorem PvsNP.additive_evolution_recovers_trajectory_from_its_defects {U : Type} [AddCommGroup U] (A : U →+ U) (actual : ℕ → U) (time : ℕ) :
    let source := fun
      | 0 => actual 0
      | t + 1 => actual (t + 1) - A (actual t)
    actual time = ∑ s ∈ Finset.range (time + 1), (A^[time - s]) (source s) := by sorry
