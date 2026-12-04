-- Prove2me | Definitions.hex_7b.hex_aa.Def_MetricVoting_Computation_GibbsRangeApproximation
-- name    : MetricVoting_Computation_GibbsRangeApproximation
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:50:37.742481+00:00
-- url     : https://prove2.me/theorems/7baaf39f-6a58-5262-8c70-82c6ebbb2143
-- title:
--   Rational Gibbs approximation for arbitrary rational energies
-- statement:
--   This removes the bounded-exponent side condition from the executable finite
--   Gibbs approximation.  Every finite rational exponent is handled by certified
--   range reduction; `none` continues to represent infinite energy and receives
--   exactly zero mass.

import Definitions.hex_96.hex_8c.Def_MetricVoting_Computation_ExpRangeReduction
import Definitions.hex_35.hex_7f.Def_MetricVoting_Computation_GibbsApproximation

/-!
# Rational Gibbs approximation for arbitrary rational energies

This removes the bounded-exponent side condition from the executable finite
Gibbs approximation.  Every finite rational exponent is handled by certified
range reduction; `none` continues to represent infinite energy and receives
exactly zero mass.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open scoped BigOperators
open Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Range-reduced rational Gibbs weight. -/
def rationalGibbsApproxWeightGeneral
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) (ω : Ω) : ℚ :=
  match E ω with
  | none => 0
  | some e => expScaledUpperApprox (-(η * e)) p

/-- Statewise coefficient in the propagated exponential error. -/
def rationalGibbsErrorCoefficient
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (ω : Ω) : ℝ :=
  match E ω with
  | none => 0
  | some e =>
      expRangeScale (-(η * e)) * 4 ^ (expRangeScale (-(η * e)) - 1)

/-- Sum of all statewise error coefficients. -/
def rationalGibbsTotalErrorCoefficient
    (η : ℚ) (E : Ω → RationalExtendedEnergy) : ℝ :=
  ∑ ω : Ω, rationalGibbsErrorCoefficient η E ω

theorem rationalGibbsApproxWeightGeneral_nonneg
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) (ω : Ω) :
    0 ≤ rationalGibbsApproxWeightGeneral η E p ω := by
  cases hE : E ω with
  | none => simp [rationalGibbsApproxWeightGeneral, hE]
  | some e =>
      simpa [rationalGibbsApproxWeightGeneral, hE] using
        (expScaledUpperApprox_pos (-(η * e)) p).le

theorem rationalGibbsApproxWeightGeneral_pos_of_finite
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (ω : Ω) (e : ℚ) (hE : E ω = some e) :
    0 < rationalGibbsApproxWeightGeneral η E p ω := by
  simp only [rationalGibbsApproxWeightGeneral, hE]
  exact expScaledUpperApprox_pos (-(η * e)) p

theorem rationalGibbsErrorCoefficient_nonneg
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (ω : Ω) :
    0 ≤ rationalGibbsErrorCoefficient η E ω := by
  cases hE : E ω with
  | none => simp [rationalGibbsErrorCoefficient, hE]
  | some e => simp [rationalGibbsErrorCoefficient, hE]

theorem rationalGibbsApproxWeightGeneral_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) (ω : Ω) :
    |((rationalGibbsApproxWeightGeneral η E p ω : ℚ) : ℝ) -
        rationalGibbsExactWeight η E ω| ≤
      (1 / (2 : ℝ) ^ p) * rationalGibbsErrorCoefficient η E ω := by
  cases hE : E ω with
  | none =>
      simp [rationalGibbsApproxWeightGeneral, rationalGibbsExactWeight,
        rationalGibbsErrorCoefficient, hE]
  | some e =>
      simpa [rationalGibbsApproxWeightGeneral, rationalGibbsExactWeight,
        rationalGibbsErrorCoefficient, hE, mul_assoc] using
        expScaledUpperApprox_error (-(η * e)) p

theorem sum_rationalGibbsApproxWeightGeneral_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) :
    ∑ ω : Ω,
        |((rationalGibbsApproxWeightGeneral η E p ω : ℚ) : ℝ) -
          rationalGibbsExactWeight η E ω| ≤
      (1 / (2 : ℝ) ^ p) * rationalGibbsTotalErrorCoefficient η E := by
  calc
    ∑ ω : Ω,
        |((rationalGibbsApproxWeightGeneral η E p ω : ℚ) : ℝ) -
          rationalGibbsExactWeight η E ω| ≤
        ∑ ω : Ω, (1 / (2 : ℝ) ^ p) *
          rationalGibbsErrorCoefficient η E ω :=
      Finset.sum_le_sum fun ω _ ↦
        rationalGibbsApproxWeightGeneral_error η E p ω
    _ = (1 / (2 : ℝ) ^ p) *
        rationalGibbsTotalErrorCoefficient η E := by
      simp [rationalGibbsTotalErrorCoefficient, Finset.mul_sum]

theorem rationalGibbsApproxWeightGeneralSum_pos
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hfinite : ∃ ω e, E ω = some e) :
    0 < RationalLottery.rationalWeightSum
      (rationalGibbsApproxWeightGeneral η E p) := by
  obtain ⟨ω, e, hE⟩ := hfinite
  have hpos := rationalGibbsApproxWeightGeneral_pos_of_finite
    η E p ω e hE
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (s := Finset.univ)
      (f := rationalGibbsApproxWeightGeneral η E p)
      (fun u _ ↦ rationalGibbsApproxWeightGeneral_nonneg η E p u)
      (Finset.mem_univ ω))

/-- Rational Gibbs lottery for arbitrary rational finite energies. -/
def rationalGibbsLotteryGeneral
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hfinite : ∃ ω e, E ω = some e) : RationalLottery Ω :=
  RationalLottery.ofWeights (rationalGibbsApproxWeightGeneral η E p)
    (rationalGibbsApproxWeightGeneral_nonneg η E p)
    (rationalGibbsApproxWeightGeneralSum_pos η E p hfinite)

private theorem rationalGibbsExactWeightSum_pos
    (η : ℚ) (E : Ω → RationalExtendedEnergy)
    (hfinite : ∃ ω e, E ω = some e) :
    0 < ∑ ω : Ω, rationalGibbsExactWeight η E ω := by
  obtain ⟨ω, e, hE⟩ := hfinite
  have hpos : 0 < rationalGibbsExactWeight η E ω := by
    simp [rationalGibbsExactWeight, hE, Real.exp_pos]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (s := Finset.univ)
      (f := rationalGibbsExactWeight η E)
      (fun u _ ↦ rationalGibbsExactWeight_nonneg η E u)
      (Finset.mem_univ ω))

theorem rationalGibbsExactWeight_le_approx
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) (ω : Ω) :
    rationalGibbsExactWeight η E ω ≤
      ((rationalGibbsApproxWeightGeneral η E p ω : ℚ) : ℝ) := by
  cases hE : E ω with
  | none => simp [rationalGibbsExactWeight, rationalGibbsApproxWeightGeneral, hE]
  | some e =>
      simpa [rationalGibbsExactWeight, rationalGibbsApproxWeightGeneral, hE] using
        exp_le_expScaledUpperApprox (-(η * e)) p

theorem rationalGibbsLotteryGeneral_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hfinite : ∃ ω e, E ω = some e) :
    (rationalGibbsLotteryGeneral η E p hfinite).l1Distance
        (fun ω ↦ rationalGibbsExactWeight η E ω /
          ∑ u : Ω, rationalGibbsExactWeight η E u) ≤
      2 * ((1 / (2 : ℝ) ^ p) *
        rationalGibbsTotalErrorCoefficient η E) /
          (((RationalLottery.rationalWeightSum
            (rationalGibbsApproxWeightGeneral η E p) : ℚ)) : ℝ) := by
  have hbase := RationalLottery.ofWeights_l1_error
    (rationalGibbsApproxWeightGeneral η E p)
    (rationalGibbsExactWeight η E)
    (rationalGibbsApproxWeightGeneral_nonneg η E p)
    (rationalGibbsExactWeight_nonneg η E)
    (rationalGibbsApproxWeightGeneralSum_pos η E p hfinite)
    (rationalGibbsExactWeightSum_pos η E hfinite)
  exact hbase.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sum_rationalGibbsApproxWeightGeneral_error η E p) (by norm_num))
    (by
      exact_mod_cast
        (rationalGibbsApproxWeightGeneralSum_pos η E p hfinite).le))

/-- Infinite-energy states receive exactly zero mass. -/
theorem rationalGibbsLotteryGeneral_infinite_mass
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hfinite : ∃ ω e, E ω = some e)
    (ω : Ω) (hω : E ω = none) :
    (rationalGibbsLotteryGeneral η E p hfinite).mass ω = 0 := by
  simp [rationalGibbsLotteryGeneral, RationalLottery.ofWeights_mass,
    rationalGibbsApproxWeightGeneral, hω]

/-- Arbitrarily accurate rational normalization for every finite rational
energy table, with no bounded-exponent assumption. -/
theorem exists_rationalGibbsLotteryGeneral_precision
    (η : ℚ) (E : Ω → RationalExtendedEnergy)
    (hfinite : ∃ ω e, E ω = some e) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℕ,
      (rationalGibbsLotteryGeneral η E p hfinite).l1Distance
          (fun ω ↦ rationalGibbsExactWeight η E ω /
            ∑ u : Ω, rationalGibbsExactWeight η E u) < ε ∧
        ∀ ω, E ω = none →
          (rationalGibbsLotteryGeneral η E p hfinite).mass ω = 0 := by
  let W : ℝ := ∑ ω : Ω, rationalGibbsExactWeight η E ω
  let A : ℝ := rationalGibbsTotalErrorCoefficient η E
  let B : ℝ := 2 * A / W
  have hW : 0 < W := rationalGibbsExactWeightSum_pos η E hfinite
  have hA : 0 ≤ A := by
    dsimp [A, rationalGibbsTotalErrorCoefficient]
    exact Finset.sum_nonneg fun ω _ ↦
      rationalGibbsErrorCoefficient_nonneg η E ω
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hA) hW.le
  have htend : Tendsto (fun p : ℕ => B * (1 / 2 : ℝ) ^ p) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  have hevent := (tendsto_order.1 htend).2 ε hε
  obtain ⟨p, hp⟩ := hevent.exists
  refine ⟨p, ?_, fun ω hω ↦
    rationalGibbsLotteryGeneral_infinite_mass η E p hfinite ω hω⟩
  have herror := rationalGibbsLotteryGeneral_error η E p hfinite
  have hsumLower : W ≤
      (((RationalLottery.rationalWeightSum
        (rationalGibbsApproxWeightGeneral η E p) : ℚ)) : ℝ) := by
    dsimp [W, RationalLottery.rationalWeightSum]
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun ω _ ↦
      rationalGibbsExactWeight_le_approx η E p ω
  have hsumApprox : 0 <
      (((RationalLottery.rationalWeightSum
        (rationalGibbsApproxWeightGeneral η E p) : ℚ)) : ℝ) := by
    exact_mod_cast rationalGibbsApproxWeightGeneralSum_pos η E p hfinite
  calc
    (rationalGibbsLotteryGeneral η E p hfinite).l1Distance
          (fun ω ↦ rationalGibbsExactWeight η E ω /
            ∑ u : Ω, rationalGibbsExactWeight η E u) ≤
        2 * ((1 / (2 : ℝ) ^ p) * A) /
          (((RationalLottery.rationalWeightSum
            (rationalGibbsApproxWeightGeneral η E p) : ℚ)) : ℝ) := by
      simpa [A] using herror
    _ ≤ 2 * ((1 / (2 : ℝ) ^ p) * A) / W := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hA))
        hW hsumLower
    _ = B * (1 / 2 : ℝ) ^ p := by
      dsimp [B]
      have hpow : 1 / (2 : ℝ) ^ p = (1 / 2 : ℝ) ^ p := by
        rw [one_div, one_div, inv_pow]
      rw [hpow]
      ring
    _ < ε := hp

end

end MetricVoting.Computation


