-- Prove2me | solution 1 for ErdosProblems.Erdos269.threePrimeHeight_dyadicBlock_succ
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T20:00:41.733686+00:00
-- url     : https://prove2.me/submissions/51d11d74-7fac-442c-b3df-622273635dff

import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Theorems.hex_f5.hex_48.Thm_ErdosProblems_Erdos269_exists_dyadicInternalPower_iff_log_succ
import Theorems.hex_51.hex_2b.Thm_ErdosProblems_Erdos269_log_dyadic_succ_eq_of_no_internalPower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős #269: the three-prime running-LCM coordinate

This module starts the problem-owned formalization of the first unresolved
three-prime case.  It records the exact computational height used by the
running-LCM representation, its cubic majorant, the smallest non-separation
fixture for `{2,3,5}`, the variable-base tail-state update, and the uniform
quadratic bound for actual filtered smooth-number shells.

No declaration here asserts irrationality or transcendence of a three-prime
value.  The missing producer is still an infinite residue-escape or genuinely
higher-dimensional analytic theorem.
-/

namespace ErdosProblems.Erdos269
open scoped BigOperators































/-! ## Finite pure-power jump enumeration -/

















/-! ## Single-coordinate jump ratios -/













/-! ## Finite jump grouping -/













/-! The first exact `{2,3,5}` kernel values. -/















/-! ## Exact short-shell multiplicity bounds -/













/-! ## Exact dyadic block geometry for `{2,3,5}` -/
end ErdosProblems.Erdos269

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
theorem solution (a : ℕ) :
    threePrimeHeight 2 3 5 (2 ^ (a + 1)) =
      dyadicBlockBase235 a * threePrimeHeight 2 3 5 (2 ^ a) := by
  classical
  have h2 : Nat.log 2 (2 ^ (a + 1)) = Nat.log 2 (2 ^ a) + 1 := by
    simp
  by_cases h3 : ∃ e, DyadicInternalPower 3 a e
  · have h3Log :=
      (exists_dyadicInternalPower_iff_log_succ
        (p := 3) (a := a) (by norm_num) (by exact ⟨1, by norm_num⟩)).1 h3
    by_cases h5 : ∃ e, DyadicInternalPower 5 a e
    · have h5Log :=
        (exists_dyadicInternalPower_iff_log_succ
          (p := 5) (a := a) (by norm_num) (by exact ⟨2, by norm_num⟩)).1 h5
      simp only [threePrimeHeight]
      rw [h2, h3Log, h5Log]
      simp [dyadicBlockBase235, h3, h5]
      ring
    · have h5Log := log_dyadic_succ_eq_of_no_internalPower
        (p := 5) (a := a) (by norm_num) (by exact ⟨2, by norm_num⟩) h5
      simp only [threePrimeHeight]
      rw [h2, h3Log, h5Log]
      simp [dyadicBlockBase235, h3, h5]
      ring
  · have h3Log := log_dyadic_succ_eq_of_no_internalPower
      (p := 3) (a := a) (by norm_num) (by exact ⟨1, by norm_num⟩) h3
    by_cases h5 : ∃ e, DyadicInternalPower 5 a e
    · have h5Log :=
        (exists_dyadicInternalPower_iff_log_succ
          (p := 5) (a := a) (by norm_num) (by exact ⟨2, by norm_num⟩)).1 h5
      simp only [threePrimeHeight]
      rw [h2, h3Log, h5Log]
      simp [dyadicBlockBase235, h3, h5]
      ring
    · have h5Log := log_dyadic_succ_eq_of_no_internalPower
        (p := 5) (a := a) (by norm_num) (by exact ⟨2, by norm_num⟩) h5
      simp only [threePrimeHeight]
      rw [h2, h3Log, h5Log]
      simp [dyadicBlockBase235, h3, h5]
      ring
