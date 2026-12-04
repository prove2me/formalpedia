-- Prove2me | Theorems.hex_f3.hex_ee.Thm_Kyprianou_Ch07_reflectedDensityCharacteristicTransformV1
-- name    : Kyprianou.Ch07.reflectedDensityCharacteristicTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:59:36.691936+00:00
-- url     : https://prove2.me/theorems/f3ee4f4f-d1ba-553d-92e5-4fd585a94fff
-- title:
--   Reflection of a density and its characteristic transform
-- statement:
--   Reflection under negation maps a nonnegative measurable Lebesgue density to the reflected density and negates the frequency in its characteristic transform.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.reflectedDensityCharacteristicTransformV1 (F : ℝ → ENNReal) (hF : Measurable F) :
    Measure.map (fun x : ℝ => -x) (volume.withDensity F) =
      volume.withDensity (fun x => F (-x)) ∧
    ∀ θ : ℝ, charFun (volume.withDensity (fun x => F (-x))) θ =
      charFun (volume.withDensity F) (-θ) := by sorry
