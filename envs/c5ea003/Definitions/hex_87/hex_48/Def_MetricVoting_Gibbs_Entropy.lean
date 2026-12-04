-- Prove2me | Definitions.hex_87.hex_48.Def_MetricVoting_Gibbs_Entropy
-- name    : MetricVoting_Gibbs_Entropy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:08.647605+00:00
-- url     : https://prove2.me/theorems/874876db-1dd2-5bb2-a41b-f8fbedf49d1d
-- title:
--   Entropy bound for a finite probability vector
-- statement:
--   This is the finite-dimensional entropy estimate needed for the Gibbs
--   variational inequality.  It is proved directly from `log x ≤ x - 1`; no
--   measure-theoretic entropy library or additional axiom is used.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy bound for a finite probability vector

This is the finite-dimensional entropy estimate needed for the Gibbs
variational inequality.  It is proved directly from `log x ≤ x - 1`; no
measure-theoretic entropy library or additional axiom is used.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators

noncomputable section

/-- The continuous convention for the entropy summand: `-x log x`, with value
zero at `x = 0`. -/
def entropyTerm (x : ℝ) : ℝ :=
  if x = 0 then 0 else -x * Real.log x

/-- Shannon entropy of a real probability vector on a finite type. -/
def entropy {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, entropyTerm (p ω)

private theorem entropyTerm_le_card_term {N x : ℝ}
    (hN : 0 < N) (hx : 0 ≤ x) :
    entropyTerm x ≤ x * Real.log N + N⁻¹ - x := by
  by_cases hx0 : x = 0
  · subst x
    simp [entropyTerm, (inv_pos.mpr hN).le]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hNx : 0 < N * x := mul_pos hN hxpos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hNx)
    rw [Real.log_inv, Real.log_mul hN.ne' hxpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx
    have hright : x * ((N * x)⁻¹ - 1) = N⁻¹ - x := by
      field_simp [hN.ne', hxpos.ne']
    rw [hright] at hmul
    simp only [entropyTerm, if_neg hx0]
    linarith

/-- Entropy of a probability vector on a nonempty finite type is at most the
logarithm of the number of states. -/
theorem entropy_le_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω : Ω, p ω = 1) :
    entropy p ≤ Real.log (Fintype.card Ω) := by
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  calc
    entropy p ≤ ∑ ω : Ω, (p ω * Real.log N + N⁻¹ - p ω) := by
      exact Finset.sum_le_sum (fun ω _ ↦ entropyTerm_le_card_term hN (hp ω))
    _ = (∑ ω : Ω, p ω) * Real.log N +
        (Fintype.card Ω : ℝ) * N⁻¹ - ∑ ω : Ω, p ω := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      simp
    _ = Real.log N := by
      rw [hsum]
      change 1 * Real.log N + N * N⁻¹ - 1 = Real.log N
      field_simp [hN.ne']
      ring
    _ = Real.log (Fintype.card Ω) := rfl

end

end MetricVoting.Gibbs


