-- Prove2me | Theorems.hex_fd.hex_9b.Thm_Auto_aux_norm_iteratedDeriv_standardBumpMultiplier_le
-- name    : Auto.aux_norm_iteratedDeriv_standardBumpMultiplier_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:27.990555+00:00
-- url     : https://prove2.me/theorems/fd9be427-ec63-5f5b-87d2-a1bd06c6a6ca
-- title:
--   Auto: aux norm iterated Deriv standard Bump Multiplier le
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this bounds each derivative of
--   $(2\pi i\xi)^m$ on the Fourier support interval.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3227-L3250
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3227-L3250

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_norm_iteratedDeriv_standardBumpMultiplier_le (m q : ℕ) (x : ℝ)
    (hx : |x| ≤ 1) :
    ‖iteratedDeriv q
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) x‖ ≤
      (2 : ℝ) ^ (4 * m + q ^ 2) := by sorry
