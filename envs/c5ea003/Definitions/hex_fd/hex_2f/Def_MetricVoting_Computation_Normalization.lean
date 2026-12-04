-- Prove2me | Definitions.hex_fd.hex_2f.Def_MetricVoting_Computation_Normalization
-- name    : MetricVoting_Computation_Normalization
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:42.588518+00:00
-- url     : https://prove2.me/theorems/fd2f31b7-0e4e-5d08-ac6f-64318ae10b61
-- title:
--   Certified normalization of rational weights
-- statement:
--   The executable operation in this file divides a finite vector of nonnegative
--   rational weights by its rational sum.  The main theorem quantifies how
--   additive errors in unnormalised weights propagate through normalization.

import Definitions.hex_dd.hex_2c.Def_MetricVoting_Computation_RationalLottery
import Mathlib.Algebra.BigOperators.Field

/-!
# Certified normalization of rational weights

The executable operation in this file divides a finite vector of nonnegative
rational weights by its rational sum.  The main theorem quantifies how
additive errors in unnormalised weights propagate through normalization.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open scoped BigOperators
open Finset

section RealNormalization

variable {Ω : Type*} [Fintype Ω]

/-- Stability of normalization in `ℓ¹`.  The denominator on the right is the
sum of the approximate weights, so the theorem is directly usable with a
certified positive rational lower bound. -/
theorem l1_normalize_le (a w : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hw : ∀ ω, 0 ≤ w ω)
    (hA : 0 < ∑ ω : Ω, a ω) (hW : 0 < ∑ ω : Ω, w ω) :
    ∑ ω : Ω,
        |a ω / (∑ u : Ω, a u) - w ω / (∑ u : Ω, w u)| ≤
      2 * (∑ ω : Ω, |a ω - w ω|) / (∑ u : Ω, a u) := by
  let A : ℝ := ∑ ω : Ω, a ω
  let W : ℝ := ∑ ω : Ω, w ω
  let Δ : ℝ := ∑ ω : Ω, |a ω - w ω|
  have hA0 : A ≠ 0 := by simpa [A] using hA.ne'
  have hW0 : W ≠ 0 := by simpa [W] using hW.ne'
  have hAW : A * W ≠ 0 := mul_ne_zero hA0 hW0
  have hsumdiff : |W - A| ≤ Δ := by
    calc
      |W - A| = |∑ ω : Ω, (w ω - a ω)| := by
        simp [A, W, Finset.sum_sub_distrib]
      _ ≤ ∑ ω : Ω, |w ω - a ω| := Finset.abs_sum_le_sum_abs _ _
      _ = Δ := by
        simp only [abs_sub_comm]
        rfl
  have hpoint : ∀ ω : Ω,
      |a ω / A - w ω / W| ≤
        |a ω - w ω| / A + w ω * |W - A| / (A * W) := by
    intro ω
    have hid :
        a ω / A - w ω / W =
          (a ω - w ω) / A + w ω * (W - A) / (A * W) := by
      field_simp [hA0, hW0, hAW]
      ring
    rw [hid]
    calc
      |(a ω - w ω) / A + w ω * (W - A) / (A * W)|
          ≤ |(a ω - w ω) / A| + |w ω * (W - A) / (A * W)| :=
            abs_add_le _ _
      _ = |a ω - w ω| / A + w ω * |W - A| / (A * W) := by
        rw [abs_div, abs_of_pos hA, abs_div, abs_mul,
          abs_of_nonneg (hw ω), abs_mul, abs_of_pos hA, abs_of_pos hW]
  calc
    ∑ ω : Ω, |a ω / (∑ u : Ω, a u) - w ω / (∑ u : Ω, w u)|
        = ∑ ω : Ω, |a ω / A - w ω / W| := by rfl
    _ ≤ ∑ ω : Ω,
        (|a ω - w ω| / A + w ω * |W - A| / (A * W)) :=
      Finset.sum_le_sum fun ω _ ↦ hpoint ω
    _ = Δ / A + |W - A| / A := by
      rw [Finset.sum_add_distrib]
      rw [← Finset.sum_div]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      dsimp [Δ, W]
      field_simp [hA0, hW0, hAW]
    _ ≤ Δ / A + Δ / A := by
      gcongr
    _ = 2 * Δ / A := by ring
    _ = 2 * (∑ ω : Ω, |a ω - w ω|) /
        (∑ u : Ω, a u) := by rfl

end RealNormalization

namespace RationalLottery

variable {Ω : Type*} [Fintype Ω]

/-- Sum of a finite vector of rational weights. -/
def rationalWeightSum (a : Ω → ℚ) : ℚ := ∑ ω : Ω, a ω

/-- Executable rational normalization. -/
def normalizeRationalWeights (a : Ω → ℚ) (ω : Ω) : ℚ :=
  a ω / rationalWeightSum a

/-- A positive vector of rational weights determines a rational lottery. -/
def ofWeights (a : Ω → ℚ) (ha : ∀ ω, 0 ≤ a ω)
    (hA : 0 < rationalWeightSum a) : RationalLottery Ω where
  mass := normalizeRationalWeights a
  nonneg := fun ω ↦ div_nonneg (ha ω) hA.le
  sum_mass := by
    rw [show (∑ ω : Ω, normalizeRationalWeights a ω) =
      (∑ ω : Ω, a ω) / rationalWeightSum a by
        simp [normalizeRationalWeights, ← Finset.sum_div]]
    change rationalWeightSum a / rationalWeightSum a = 1
    exact div_self hA.ne'

@[simp] theorem ofWeights_mass (a : Ω → ℚ) (ha : ∀ ω, 0 ≤ a ω)
    (hA : 0 < rationalWeightSum a) (ω : Ω) :
    (ofWeights a ha hA).mass ω = a ω / rationalWeightSum a := rfl

/-- Error propagation from rational unnormalised weights to the corresponding
rational lottery. -/
theorem ofWeights_l1_error (a : Ω → ℚ) (w : Ω → ℝ)
    (ha : ∀ ω, 0 ≤ a ω) (hw : ∀ ω, 0 ≤ w ω)
    (hA : 0 < rationalWeightSum a) (hW : 0 < ∑ ω : Ω, w ω) :
    (ofWeights a ha hA).l1Distance
        (fun ω ↦ w ω / ∑ u : Ω, w u) ≤
      2 * (∑ ω : Ω, |(a ω : ℝ) - w ω|) /
        ((rationalWeightSum a : ℚ) : ℝ) := by
  have hAR : 0 < ∑ ω : Ω, (a ω : ℝ) := by
    rw [← Rat.cast_sum]
    exact_mod_cast hA
  simpa [l1Distance, ofWeights_mass, rationalWeightSum,
    normalizeRationalWeights] using
    (l1_normalize_le (fun ω ↦ (a ω : ℝ)) w
      (fun ω ↦ by
        change (0 : ℝ) ≤ (a ω : ℝ)
        exact_mod_cast ha ω) hw hAR hW)

end RationalLottery

end MetricVoting.Computation


