-- Prove2me | Theorems.hex_04.hex_ed.Thm_Catalog_Novelty_QuantCurvature_quadExcess_le_curvatureBound
-- name    : Catalog.Novelty.QuantCurvature.quadExcess_le_curvatureBound
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:16:12.112233+00:00
-- url     : https://prove2.me/theorems/04edb0df-683d-4faa-a748-155b0d4ee0e6
-- title:
--   Curvature bound.
-- statement:
--   **Curvature bound.**  A `b`-bit quantiser with dynamic-range constant `c`
--   (coordinatewise error at most `c / 2 ^ b`) increases a quadratic loss with
--   eigenvalues bounded by `Λ` by at most `curvatureBound (n Λ c² / 2) b`.
--
--   ```lean
--   theorem Catalog.Novelty.QuantCurvature.quadExcess_le_curvatureBound{n : ℕ} (lam e : Fin n → ℝ) (Λ c : ℝ) (b : ℕ)
--       (hlam : ∀ i, 0 ≤ lam i) (hΛ : ∀ i, lam i ≤ Λ)
--       (he : ∀ i, |e i| ≤ c / 2 ^ b) :
--       quadExcess lam e ≤ curvatureBound (n * Λ * c ^ 2 / 2) b := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/QuantCurvatureNoFloor.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/QuantCurvatureNoFloor.lean#L60

-- Thm stub generated from Novelty/QuantCurvatureNoFloor.lean
import Mathlib
import Definitions.hex_14.hex_43.Def_Novelty_QuantCurvatureNoFloor
import Definitions.hex_6a.hex_7a.Def_Novelty_WeightQuantFloorLadder

/-!
# Curvature explains the weight ladder: a `4`-per-bit ceiling and no intrinsic floor

Companion to `Novelty.WeightQuantFloorLadder` (NET-95).  The measured k-quant
ladder obeys a geometric law with per-bit factor in `[5/2, 3]`.  This file gives
the structural model that *predicts* such a law, and proves the two statements
that dissolve the alleged "sub-6-bit floor".

**The model.**  Near a trained optimum the loss increase caused by a weight
perturbation `e` is, to second order, the quadratic form
`quadExcess lam e = ½ ∑ᵢ λᵢ eᵢ²` in the Hessian eigenbasis.  A `b`-bit quantiser
with dynamic-range constant `c` produces `|eᵢ| ≤ c / 2 ^ b`.  Hence

  `quadExcess ≤ (n Λ c² / 2) / 4 ^ b = curvatureBound K b`.

**Two consequences.**

* `curvatureBound_per_bit` — the model's degradation is multiplied by *exactly*
  `4` per bit removed.  So `4` is the theoretical ceiling of the per-bit rate,
  and `measured_ladder_beats_curvature_ceiling` records that the measured ladder
  stays strictly below it at every pair of rungs (observed rates `2.54`–`2.98`):
  calibration-aware k-quants beat the naive curvature prediction.
* `quantizer_quality_is_a_bit_shift` — a quantiser that is `2 ^ j` times more
  accurate is worth *exactly* `j` bits: the degradation bound at bit width `b`
  with constant `c / 2 ^ j` equals the bound at width `b + j` with constant `c`.
  Combined with `no_intrinsic_floor` (for any bit width and any tolerance there
  is a quantiser quality meeting the tolerance *at that width*) this is the NET-95
  law in formal form: **the floor is a property of (quantiser quality × scale),
  never of the bit width alone.**

Finally `curvatureBound_convexOn` shows the model curve is convex in the bit
width — the "gentle convex curve" of the measurement — and `no_bit_width_floor`
shows that in this model no finite bit width is undeployable.
-/

open Catalog.Novelty.QuantCurvature

open Finset Catalog.Novelty.WeightQuantFloor

/-! ## 1. The second-order model -/

theorem Catalog.Novelty.QuantCurvature.quadExcess_le_curvatureBound{n : ℕ} (lam e : Fin n → ℝ) (Λ c : ℝ) (b : ℕ)
    (hlam : ∀ i, 0 ≤ lam i) (hΛ : ∀ i, lam i ≤ Λ)
    (he : ∀ i, |e i| ≤ c / 2 ^ b) :
    quadExcess lam e ≤ curvatureBound (n * Λ * c ^ 2 / 2) b := by sorry
