-- Prove2me | Definitions.hex_85.hex_2b.Def_MetricVoting_Gibbs_Real
-- name    : MetricVoting_Gibbs_Real
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:29.322483+00:00
-- url     : https://prove2.me/theorems/852b0391-2eae-5a2c-8332-80bfe594e0d7
-- title:
--   Real-valued bridges for finite Gibbs distributions
-- statement:
--   The public Gibbs construction is `ENNReal`-valued so that infinite energies
--   are represented without a side convention.  This file proves the finite-sum
--   real identities used by the paper's expectation and tail calculations.

import Definitions.hex_da.hex_0c.Def_MetricVoting_Gibbs_Basic

/-!
# Real-valued bridges for finite Gibbs distributions

The public Gibbs construction is `ENNReal`-valued so that infinite energies
are represented without a side convention.  This file proves the finite-sum
real identities used by the paper's expectation and tail calculations.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The real partition function associated with `partition`. -/
def realPartition (η : ℝ) (E : Ω → ENNReal) : ℝ :=
  (partition η E).toReal

/-- The real mass of a Gibbs state. -/
def probability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) : ℝ :=
  (distribution η E hfinite ω).toReal

/-- Infinite energy is represented by zero inside real expectations.  This is
harmless because the corresponding Gibbs mass is zero. -/
def finiteEnergy (E : Ω → ENNReal) (ω : Ω) : ℝ :=
  (E ω).toReal

/-- The finite-state expectation of an energy under its Gibbs law. -/
def energyExpectation (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) : ℝ :=
  ∑ ω : Ω, probability η E hfinite ω * finiteEnergy E ω

omit [Fintype Ω] in
@[simp] theorem rawWeight_toReal (η : ℝ) (E : Ω → ENNReal) (ω : Ω) :
    (rawWeight η E ω).toReal =
      if E ω = ⊤ then 0 else Real.exp (-η * (E ω).toReal) := by
  by_cases hω : E ω = ⊤
  · simp [rawWeight, hω]
  · simp [rawWeight, hω, (Real.exp_pos _).le]

theorem realPartition_pos (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) : 0 < realPartition η E := by
  exact ENNReal.toReal_pos
    (ne_of_gt (partition_pos η E hfinite)) (partition_ne_top η E)

@[simp]
theorem probability_apply (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    probability η E hfinite ω =
      (rawWeight η E ω).toReal * (realPartition η E)⁻¹ := by
  simp [probability, distribution_apply, realPartition]

theorem probability_apply_of_finite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω ≠ ⊤) :
    probability η E hfinite ω =
      Real.exp (-η * (E ω).toReal) / realPartition η E := by
  rw [probability_apply, rawWeight_toReal]
  simp [hω, div_eq_mul_inv]

@[simp]
theorem probability_apply_of_infinite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω = ⊤) :
    probability η E hfinite ω = 0 := by
  simp [probability, distribution_apply_of_infinite η E hfinite ω hω]

theorem probability_pos_of_finite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω ≠ ⊤) :
    0 < probability η E hfinite ω := by
  exact ENNReal.toReal_pos
    (ne_of_gt (distribution_apply_pos_of_finite η E hfinite ω hω))
    ((distribution η E hfinite).apply_ne_top ω)

theorem probability_nonneg (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    0 ≤ probability η E hfinite ω :=
  ENNReal.toReal_nonneg

theorem sum_probability_eq_one (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    ∑ ω : Ω, probability η E hfinite ω = 1 := by
  let p := distribution η E hfinite
  calc
    ∑ ω : Ω, probability η E hfinite ω = (∑ ω : Ω, p ω).toReal := by
      symm
      exact ENNReal.toReal_sum (fun ω _ ↦ p.apply_ne_top ω)
    _ = 1 := by
      have hp : ∑ ω : Ω, p ω = 1 := by
        simpa only [tsum_fintype] using p.tsum_coe
      rw [hp]
      simp

theorem energyExpectation_nonneg (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    0 ≤ energyExpectation η E hfinite := by
  exact Finset.sum_nonneg (fun ω _ ↦
    mul_nonneg (probability_nonneg η E hfinite ω) ENNReal.toReal_nonneg)

end

end MetricVoting.Gibbs


