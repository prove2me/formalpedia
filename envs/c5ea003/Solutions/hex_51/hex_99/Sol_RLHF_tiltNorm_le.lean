-- Prove2me | solution 1 for RLHF.tiltNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T17:06:20.632274+00:00
-- url     : https://prove2.me/submissions/346ce827-bd6a-483b-a552-2fab55d05897

-- Sol generated from Algebra/RLHFMeanAbsoluteDeviation.lean
import Mathlib
import Definitions.hex_12.hex_ef.Def_Algebra_RLHFDriftCore
import Definitions.hex_c7.hex_52.Def_Algebra_RLHFMeanAbsoluteDeviation
import Theorems.hex_8c.hex_16.Thm_RLHF_abs_sub_mean_le_range
import Theorems.hex_4e.hex_2c.Thm_RLHF_sum_centered

/-!
# The sharp alignment-drift constant is the mean absolute deviation

Domain: Algebra (convex analysis × information theory × alignment theory).

Conjecture **C1** of the drift thread said that the constant in the `Θ(β⁻¹)` alignment
drift law `‖π_β − p‖₁ ≲ c/β` is the reward *standard deviation* `σ_p(r)`, refining the
earlier reward-*range* constant; the catalogue proves
`‖π_β − p‖₁ ≤ √(2 e^{range r/β} Var_p r)/β` and sandwiches an explicit family between
`σ/(2β)` and `3σ/β`.  What was left open was **the absolute constant**.

This file settles it, and the answer is *not* `σ_p(r)`.  The exact first-order drift
constant is the **mean absolute deviation**

  `MAD_p(r) = 𝔼_p |r − 𝔼_p r| ≤ σ_p(r)`,

with a *quantitative, non-asymptotic* two-sided estimate valid as soon as the
temperature exceeds the reward range:

* `RLHF.l1_drift_upper_mad` — `‖π_β − p‖₁ ≤ MAD_p(r)/β + 2 Var_p(r)/β²`;
* `RLHF.l1_drift_lower_mad` — `‖π_β − p‖₁ ≥ MAD_p(r)/β − 3 Var_p(r)/β²`;
* `RLHF.l1_drift_tendsto_mad` — hence `β·‖π_β − p‖₁ → MAD_p(r)` as `β → ∞`, so the
  constant `1` is attained by `MAD` and by no smaller functional.

The comparison with C1 is exact, via the *deviation defect identity*
`Var_p(r) − MAD_p(r)² = 𝔼_p(|r − 𝔼r| − MAD)²`:

* `RLHF.mad_le_sqrt_variance` — `MAD_p(r) ≤ σ_p(r)` always, so the σ-law of C1 is
  never violated;
* `RLHF.mad_eq_sqrt_variance_iff` — equality holds **iff** `|r − 𝔼_p r|` is constant,
  i.e. exactly for the balanced two-valued rewards.  This explains why the two-point
  family of `RLHF.variance_constant_optimal` saturated the σ-law: it is the unique
  saturating shape.
* `RLHF.mad_sq_spike_eq` — on the rare-spike family `p(true) = ε`, `r = 1_{true}`,
  `MAD² = 4ε(1−ε)·Var`, so the σ-constant is off by the unbounded factor
  `1/(2√(ε(1−ε)))`: the MAD law is *strictly*, and unboundedly, sharper.

The proof is a centred second-order expansion of the exponential tilt: writing
`u = r − 𝔼_p r`, `s = u/β` and `W = 𝔼_p e^{s}`, one has `π_β = p e^{s}/W`, `W ≥ 1` by
Jensen, `W ≤ 1 + Var/β²` by the quadratic Taylor bound `|e^x − 1 − x| ≤ x²` for
`|x| ≤ 1`, and the triangle inequality transfers `|e^{s} − W| ≈ |s|` termwise.
-/

open RLHF

open Finset

variable {Ω : Type*} [Fintype Ω]

/-! ## 1. The deviation defect identity: `MAD ≤ σ` and its equality case -/





variable [Nonempty Ω]


/-! ## 2. The centred tilt normaliser -/





/-! ## 3. The Gibbs policy in centred form -/




/-! ## 4. The sharp two-sided drift law -/





/-! ## 5. Separation from the standard-deviation law: the rare-spike family -/










open RLHF in
theorem solution{β : ℝ} {r p : Ω → ℝ} (hβ : 0 < β) (hp : IsDist p)
    (hr : rewardRange r ≤ β) :
    tiltNorm β r p ≤ 1 + variance p r / β ^ 2 := by
  have hsmall : ∀ y, |(r y - mean p r) / β| ≤ 1 := by
    intro y
    rw [abs_div, abs_of_pos hβ, div_le_one hβ]
    exact le_trans (abs_sub_mean_le_range hp y) hr
  have hle : ∀ y ∈ (univ : Finset Ω), p y * Real.exp ((r y - mean p r) / β)
      ≤ p y * (1 + (r y - mean p r) / β + ((r y - mean p r) / β) ^ 2) := by
    intro y _
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg y)
    have htaylor := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hsmall y))
    linarith [htaylor.2]
  have hsum := Finset.sum_le_sum hle
  have hrhs : ∑ y, p y * (1 + (r y - mean p r) / β + ((r y - mean p r) / β) ^ 2)
      = 1 + variance p r / β ^ 2 := by
    have h : ∀ y, p y * (1 + (r y - mean p r) / β + ((r y - mean p r) / β) ^ 2)
        = p y + (1 / β) * (p y * (r y - mean p r))
          + (1 / β ^ 2) * (p y * (r y - mean p r) ^ 2) := by
      intro y; ring
    rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_centered hp r, hp.total]
    simp only [variance]
    ring
  rw [hrhs] at hsum
  exact hsum
