-- Prove2me | Theorems.hex_f4.hex_1e.Thm_Auto_aux_C_secondGaussianEstimate_eq_q_sum
-- name    : Auto.aux_C_secondGaussianEstimate_eq_q_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:27.646227+00:00
-- url     : https://prove2.me/theorems/f41e0813-d22d-5989-ba61-fa237fd82617
-- title:
--   Auto: aux C second Gaussian Estimate eq q sum
-- statement:
--   Rewrite the second-Gaussian constant in terms of powers of `(2π)⁻¹`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13749-L13761
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13749-L13761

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

theorem Auto.aux_C_secondGaussianEstimate_eq_q_sum (N : ℕ) :
    C_secondGaussianEstimate N = 8 * ∑ l ∈ Finset.range (N + 1),
      (Nat.choose N l : ℝ) * ((2 * Real.pi)⁻¹ : ℝ) ^ (N - l) *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by sorry
