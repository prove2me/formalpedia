-- Prove2me | Theorems.hex_e1.hex_df.Thm_Kyprianou_Ch06_Bridges_signedConvolutionRootRectangularTailBoundV2
-- name    : Kyprianou.Ch06.Bridges.signedConvolutionRootRectangularTailBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:54:39.523369+00:00
-- url     : https://prove2.me/theorems/e1df9b4e-425d-47e3-a873-bf21b33f2cf2
-- title:
--   Signed convolution roots inherit rectangular tail bounds
-- statement:
--   For a law supported on one spatial half-line, the mass of a convolution root outside any bounded time and spatial rectangle is at most the corresponding mass of the full law.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.signedConvolutionRootRectangularTailBoundV2 (positive : Bool) (m : Nat) (hm : 0 < m)
    (mu nu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hs : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0)
    (hr : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu)^m)
    (R : NNReal) :
    nu (Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real))ᶜ ≤
    mu (Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real))ᶜ := by
  sorry
