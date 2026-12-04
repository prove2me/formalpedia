-- Prove2me | Definitions.hex_35.hex_7f.Def_MetricVoting_Computation_GibbsApproximation
-- name    : MetricVoting_Computation_GibbsApproximation
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:29:41.063524+00:00
-- url     : https://prove2.me/theorems/357f19c3-f618-596f-9713-bffbf319f4ee
-- title:
--   Certified rational approximation of finite Gibbs lotteries
-- statement:
--   There are two complementary results here.

import Definitions.hex_fd.hex_2f.Def_MetricVoting_Computation_Normalization
import Definitions.hex_85.hex_2b.Def_MetricVoting_Gibbs_Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified rational approximation of finite Gibbs lotteries

There are two complementary results here.

* `exists_rational_gibbs_approximation` applies to the manuscript's exact
  `ENNReal`-energy Gibbs distribution and gives an arbitrarily accurate
  rational lottery, preserving every infinite-energy zero mass.
* `rationalGibbsLottery` is executable for rational finite energies (represented
  by `some e`) and infinite energy (`none`).  Its error is controlled by the
  certified exponential intervals and the normalization theorem.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open scoped BigOperators ENNReal
open Finset

noncomputable section

section ExactGibbsDensity

variable {Ω : Type*} [Fintype Ω]

/-- The exact Gibbs lottery with arbitrary `ENNReal` energies has rational
finite approximants at every positive `ℓ¹` accuracy.  Infinite energy is
explicitly preserved as rational mass zero. -/
theorem exists_rational_gibbs_approximation
    (η : ℝ) (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RationalLottery Ω,
      q.l1Distance (MetricVoting.Gibbs.probability η E hfinite) < ε ∧
      ∀ ω, E ω = ⊤ → q.mass ω = 0 := by
  let ω₀ : Ω := Classical.choose hfinite
  letI : Nonempty Ω := ⟨ω₀⟩
  obtain ⟨q, hq, hzero⟩ :=
    RationalLottery.exists_l1_approximation
      (MetricVoting.Gibbs.probability η E hfinite)
      (MetricVoting.Gibbs.probability_nonneg η E hfinite)
      (MetricVoting.Gibbs.sum_probability_eq_one η E hfinite) ε hε
  refine ⟨q, hq, ?_⟩
  intro ω hω
  apply hzero ω
  exact MetricVoting.Gibbs.probability_apply_of_infinite η E hfinite ω hω

end ExactGibbsDensity

section ExecutableRationalGibbs

variable {Ω : Type*} [Fintype Ω]

/-- `none` represents infinite energy; `some e` represents the rational finite
energy `e`. -/
abbrev RationalExtendedEnergy := Option ℚ

/-- Exact real unnormalised weight associated with a rational/infinite energy. -/
def rationalGibbsExactWeight (η : ℚ) (E : Ω → RationalExtendedEnergy)
    (ω : Ω) : ℝ :=
  match E ω with
  | none => 0
  | some e => Real.exp ((-(η * e) : ℚ) : ℝ)

/-- Executable rational unnormalised weight from the certified exponential
lower approximation. -/
def rationalGibbsApproxWeight (η : ℚ) (E : Ω → RationalExtendedEnergy)
    (p : ℕ) (ω : Ω) : ℚ :=
  match E ω with
  | none => 0
  | some e => expLowerApprox (-(η * e)) p

theorem rationalGibbsApproxWeight_nonneg
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ) (ω : Ω) :
    0 ≤ rationalGibbsApproxWeight η E p ω := by
  cases hE : E ω with
  | none => simp [rationalGibbsApproxWeight, hE]
  | some e => simp [rationalGibbsApproxWeight, hE, expLowerApprox_nonneg]

theorem rationalGibbsExactWeight_nonneg
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (ω : Ω) :
    0 ≤ rationalGibbsExactWeight η E ω := by
  cases hE : E ω with
  | none => simp [rationalGibbsExactWeight, hE]
  | some e => simp [rationalGibbsExactWeight, hE, (Real.exp_pos _).le]

/-- Each finite rational Gibbs weight has certified absolute error `2⁻ᵖ` on
the bounded exponent range.  Infinite-energy weights have exact error zero. -/
theorem rationalGibbsWeight_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1) (ω : Ω) :
    |((rationalGibbsApproxWeight η E p ω : ℚ) : ℝ) -
        rationalGibbsExactWeight η E ω| ≤ 1 / (2 : ℝ) ^ p := by
  cases hE : E ω with
  | none => simp [rationalGibbsApproxWeight, rationalGibbsExactWeight, hE]
  | some e =>
      have hx : |-(η * e)| ≤ 1 := by simpa using hbounded ω e hE
      simpa [rationalGibbsApproxWeight, rationalGibbsExactWeight, hE] using
        abs_expLowerApprox_sub_exp_le (-(η * e)) p hx

theorem sum_rationalGibbsWeight_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1) :
    ∑ ω : Ω,
        |((rationalGibbsApproxWeight η E p ω : ℚ) : ℝ) -
          rationalGibbsExactWeight η E ω| ≤
      Fintype.card Ω / (2 : ℝ) ^ p := by
  calc
    ∑ ω : Ω,
        |((rationalGibbsApproxWeight η E p ω : ℚ) : ℝ) -
          rationalGibbsExactWeight η E ω|
        ≤ ∑ _ω : Ω, 1 / (2 : ℝ) ^ p :=
      Finset.sum_le_sum fun ω _ ↦ rationalGibbsWeight_error η E p hbounded ω
    _ = Fintype.card Ω / (2 : ℝ) ^ p := by
      simp [div_eq_mul_inv]

private theorem expLowerApprox_pos_of_two_le
    (x : ℚ) (p : ℕ) (hx : |x| ≤ 1) (hp : 2 ≤ p) :
    0 < expLowerApprox x p := by
  have hxR : (-1 : ℝ) ≤ (x : ℝ) := by
    have := (abs_le.mp hx).1
    exact_mod_cast this
  have hexp : (1 / 4 : ℝ) < Real.exp (x : ℝ) := by
    have hneg : (1 / 4 : ℝ) < Real.exp (-1) :=
      lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    exact hneg.trans_le (Real.exp_le_exp.mpr hxR)
  have herr := abs_expLowerApprox_sub_exp_le x p hx
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ p :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  have hprec : 1 / (2 : ℝ) ^ p ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hle := expLowerApprox_le_exp x p hx
  have hsub : Real.exp (x : ℝ) - (expLowerApprox x p : ℝ) ≤ 1 / 4 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa [abs_sub_comm] using herr.trans hprec
  have hcast : (0 : ℝ) < (expLowerApprox x p : ℚ) := by linarith
  exact_mod_cast hcast

/-- With precision at least two bits, one finite bounded energy certifies that
the executable approximate partition function is positive. -/
theorem rationalGibbsApproxWeightSum_pos
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1)
    (hfinite : ∃ ω e, E ω = some e) (hp : 2 ≤ p) :
    0 < RationalLottery.rationalWeightSum
      (rationalGibbsApproxWeight η E p) := by
  obtain ⟨ω, e, hE⟩ := hfinite
  have hx : |-(η * e)| ≤ 1 := by simpa using hbounded ω e hE
  have hpos : 0 < rationalGibbsApproxWeight η E p ω := by
    simp [rationalGibbsApproxWeight, hE,
      expLowerApprox_pos_of_two_le (-(η * e)) p hx hp]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (s := Finset.univ)
      (f := rationalGibbsApproxWeight η E p)
      (fun u _ ↦ rationalGibbsApproxWeight_nonneg η E p u)
      (Finset.mem_univ ω))

/-- Executable rational Gibbs lottery for bounded rational exponents. -/
def rationalGibbsLottery
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1)
    (hfinite : ∃ ω e, E ω = some e) (hp : 2 ≤ p) : RationalLottery Ω :=
  RationalLottery.ofWeights (rationalGibbsApproxWeight η E p)
    (rationalGibbsApproxWeight_nonneg η E p)
    (rationalGibbsApproxWeightSum_pos η E p hbounded hfinite hp)

/-- Normalization error for the executable rational Gibbs lottery. -/
theorem rationalGibbsLottery_error
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1)
    (hfinite : ∃ ω e, E ω = some e) (hp : 2 ≤ p) :
    (rationalGibbsLottery η E p hbounded hfinite hp).l1Distance
        (fun ω ↦ rationalGibbsExactWeight η E ω /
          ∑ u : Ω, rationalGibbsExactWeight η E u) ≤
      2 * (Fintype.card Ω / (2 : ℝ) ^ p) /
        ((RationalLottery.rationalWeightSum
          (rationalGibbsApproxWeight η E p) : ℚ) : ℝ) := by
  have hW : 0 < ∑ ω : Ω, rationalGibbsExactWeight η E ω := by
    obtain ⟨ω, e, hE⟩ := hfinite
    have hpos : 0 < rationalGibbsExactWeight η E ω := by
      simp [rationalGibbsExactWeight, hE, Real.exp_pos]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (s := Finset.univ)
        (f := rationalGibbsExactWeight η E)
        (fun u _ ↦ rationalGibbsExactWeight_nonneg η E u)
        (Finset.mem_univ ω))
  have hbase := RationalLottery.ofWeights_l1_error
    (rationalGibbsApproxWeight η E p) (rationalGibbsExactWeight η E)
    (rationalGibbsApproxWeight_nonneg η E p)
    (rationalGibbsExactWeight_nonneg η E)
    (rationalGibbsApproxWeightSum_pos η E p hbounded hfinite hp) hW
  exact hbase.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sum_rationalGibbsWeight_error η E p hbounded) (by norm_num))
    (by
      exact_mod_cast
        (rationalGibbsApproxWeightSum_pos η E p hbounded hfinite hp).le))

/-- Infinite-energy states receive exactly zero rational mass. -/
theorem rationalGibbsLottery_infinite_mass
    (η : ℚ) (E : Ω → RationalExtendedEnergy) (p : ℕ)
    (hbounded : ∀ ω e, E ω = some e → |η * e| ≤ 1)
    (hfinite : ∃ ω e, E ω = some e) (hp : 2 ≤ p)
    (ω : Ω) (hω : E ω = none) :
    (rationalGibbsLottery η E p hbounded hfinite hp).mass ω = 0 := by
  simp [rationalGibbsLottery, RationalLottery.ofWeights_mass,
    rationalGibbsApproxWeight, hω]

end ExecutableRationalGibbs

end

end MetricVoting.Computation


