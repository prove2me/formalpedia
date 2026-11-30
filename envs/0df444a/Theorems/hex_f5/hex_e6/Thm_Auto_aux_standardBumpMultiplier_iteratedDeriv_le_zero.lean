-- Prove2me | Theorems.hex_f5.hex_e6.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_zero
-- name    : Auto.aux_standardBumpMultiplier_iteratedDeriv_le_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:06.92906+00:00
-- url     : https://prove2.me/theorems/f5e61cde-ce75-44e7-9a17-46b261ba8fce
-- title:
--   Auto: aux standard Bump Multiplier iterated Deriv le zero
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the order-zero case of the
--   Fourier-multiplier estimate, using the sharp Fourier profile bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4191-L4227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4191-L4227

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

theorem Auto.aux_standardBumpMultiplier_iteratedDeriv_le_zero (m : ℕ) (xi : ℝ) :
    ‖iteratedDeriv 0
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m 0 := by sorry
