-- Prove2me | Definitions.hex_d1.hex_4d.Def_MetricVoting_Gibbs_Stability
-- name    : MetricVoting_Gibbs_Stability
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:58:15.959615+00:00
-- url     : https://prove2.me/theorems/d14dd141-153a-5ecc-b7e8-f16824ca1055
-- title:
--   Polynomial moment controls for Gibbs stability
-- statement:
--   This file derives equation `eq:moment-control` from the general moment bound.

import Definitions.hex_04.hex_a8.Def_MetricVoting_Gibbs_Moments

/-!
# Polynomial moment controls for Gibbs stability

This file derives equation `eq:moment-control` from the general moment bound.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The local-drift polynomial `A_K(t)=4(t+1)(Kt+1)`. -/
def driftPolynomial (K : ℕ) (t : ℝ) : ℝ :=
  4 * (t + 1) * (K * t + 1)

/-- First expectation in `eq:moment-control`. -/
def driftMoment (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (K : ℕ) : ℝ :=
  ∑ ω : Ω,
    probability η E hfinite ω * driftPolynomial K (finiteEnergy E ω)

/-- Second expectation in `eq:moment-control`. -/
def weightedDriftMoment (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (K : ℕ) : ℝ :=
  ∑ ω : Ω, probability η E hfinite ω *
    ((1 + finiteEnergy E ω) * (1 + driftPolynomial K (finiteEnergy E ω)))

theorem driftPolynomial_le (K : ℕ) (t : ℝ) (hK : 1 ≤ K) (ht : 0 ≤ t) :
    driftPolynomial K t ≤ 4 * K * (1 + t) ^ 2 := by
  have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hbase : 0 ≤ t + 1 := by linarith
  have hinner : (K : ℝ) * t + 1 ≤ (K : ℝ) * (1 + t) := by
    nlinarith
  calc
    driftPolynomial K t = 4 * (t + 1) * ((K : ℝ) * t + 1) := by
      simp [driftPolynomial]
    _ ≤ 4 * (t + 1) * ((K : ℝ) * (1 + t)) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num) hbase)
    _ = 4 * K * (1 + t) ^ 2 := by ring

theorem weightedDriftPolynomial_le (K : ℕ) (t : ℝ)
    (hK : 1 ≤ K) (ht : 0 ≤ t) :
    (1 + t) * (1 + driftPolynomial K t) ≤
      (1 + 4 * K) * (1 + t) ^ 3 := by
  have hbase : 0 ≤ 1 + t := by linarith
  have hsq : 1 ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
  have hA := driftPolynomial_le K t hK ht
  have hinner : 1 + driftPolynomial K t ≤
      (1 + 4 * (K : ℝ)) * (1 + t) ^ 2 := by
    nlinarith
  calc
    (1 + t) * (1 + driftPolynomial K t) ≤
        (1 + t) * ((1 + 4 * (K : ℝ)) * (1 + t) ^ 2) :=
      mul_le_mul_of_nonneg_left hinner hbase
    _ = (1 + 4 * K) * (1 + t) ^ 3 := by ring

theorem driftMoment_le_shiftedMoment (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (K : ℕ) (hK : 1 ≤ K) :
    driftMoment η E hfinite K ≤
      (4 * K : ℝ) * shiftedEnergyMoment η E hfinite 2 := by
  calc
    driftMoment η E hfinite K ≤
        ∑ ω : Ω, probability η E hfinite ω *
          ((4 * K : ℝ) * (1 + finiteEnergy E ω) ^ 2) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left
        (driftPolynomial_le K (finiteEnergy E ω) hK ENNReal.toReal_nonneg)
        (probability_nonneg η E hfinite ω)
    _ = (4 * K : ℝ) * shiftedEnergyMoment η E hfinite 2 := by
      rw [shiftedEnergyMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring

theorem weightedDriftMoment_le_shiftedMoment (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (K : ℕ) (hK : 1 ≤ K) :
    weightedDriftMoment η E hfinite K ≤
      (1 + 4 * K : ℝ) * shiftedEnergyMoment η E hfinite 3 := by
  calc
    weightedDriftMoment η E hfinite K ≤
        ∑ ω : Ω, probability η E hfinite ω *
          ((1 + 4 * K : ℝ) * (1 + finiteEnergy E ω) ^ 3) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left
        (weightedDriftPolynomial_le K (finiteEnergy E ω) hK ENNReal.toReal_nonneg)
        (probability_nonneg η E hfinite ω)
    _ = (1 + 4 * K : ℝ) * shiftedEnergyMoment η E hfinite 3 := by
      rw [shiftedEnergyMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring

/-- An explicit common constant for both expectations in
`eq:moment-control`. -/
def momentControlConstant (K : ℕ) (B : ℝ) : ℝ :=
  max 1 (max ((4 * K : ℝ) * momentConstant 2 B)
    ((1 + 4 * K : ℝ) * momentConstant 3 B))

theorem one_le_momentControlConstant (K : ℕ) (B : ℝ) :
    1 ≤ momentControlConstant K B := by
  exact le_max_left _ _

/-- Equation `eq:moment-control`, with an explicit `D_{K,B}`. -/
theorem gibbs_moment_control (η B : ℝ) (K : ℕ) (E : Ω → ENNReal)
    (hK : 1 ≤ K) (hη : 1 ≤ η) (hB0 : 0 ≤ B)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η) :
    driftMoment η E hfinite K ≤ momentControlConstant K B ∧
      weightedDriftMoment η E hfinite K ≤ momentControlConstant K B := by
  have hm2 := gibbs_shifted_energy_moment_bound η B 2 E hη hB0 hfinite hB hcard
  have hm3 := gibbs_shifted_energy_moment_bound η B 3 E hη hB0 hfinite hB hcard
  constructor
  · calc
      driftMoment η E hfinite K ≤
          (4 * K : ℝ) * shiftedEnergyMoment η E hfinite 2 :=
        driftMoment_le_shiftedMoment η E hfinite K hK
      _ ≤ (4 * K : ℝ) * momentConstant 2 B := by
        exact mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ ≤ momentControlConstant K B :=
        (le_max_left _ _).trans (le_max_right _ _)
  · calc
      weightedDriftMoment η E hfinite K ≤
          (1 + 4 * K : ℝ) * shiftedEnergyMoment η E hfinite 3 :=
        weightedDriftMoment_le_shiftedMoment η E hfinite K hK
      _ ≤ (1 + 4 * K : ℝ) * momentConstant 3 B := by
        exact mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ ≤ momentControlConstant K B :=
        (le_max_right _ _).trans (le_max_right _ _)

end

end MetricVoting.Gibbs


