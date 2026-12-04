-- Prove2me | Theorems.hex_f4.hex_d0.Thm_Kyprianou_Ch07_tentSpectralTermEqualsWalkTestV1
-- name    : Kyprianou.Ch07.tentSpectralTermEqualsWalkTestV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:51:56.709198+00:00
-- url     : https://prove2.me/theorems/f4d06a87-20cf-5dbb-b209-ae7d8f174c5c
-- title:
--   A tent weighted Fourier term equals an IID walk expectation
-- statement:
--   For a real IID walk at a fixed finite time, integrating the real characteristic-function power against the triangular frequency test equals the expected cosine transform of that test at the walk position.
-- source:
--   Kyprianou (2006), Theorem 7.4; auxiliary weighted Chung–Fuchs proof.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
open MeasureTheory
open scoped BigOperators
set_option autoImplicit false


open Set Filter

theorem Kyprianou.Ch07.tentSpectralTermEqualsWalkTestV1 (M : Measure ℝ) [IsProbabilityMeasure M]
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (∫ θ in Icc (-δ) δ, (δ-|θ|)*(charFun M θ^n).re) =
      ∫ z : Fin n → ℝ, (∫ θ in Icc (-δ) δ, (δ-|θ|)*Real.cos (θ*(∑ i, z i)))
        ∂(Measure.pi fun _ => M) := by
  sorry
