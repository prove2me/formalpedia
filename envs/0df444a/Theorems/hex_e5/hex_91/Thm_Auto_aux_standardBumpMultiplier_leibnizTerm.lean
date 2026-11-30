-- Prove2me | Theorems.hex_e5.hex_91.Thm_Auto_aux_standardBumpMultiplier_leibnizTerm
-- name    : Auto.aux_standardBumpMultiplier_leibnizTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:02.17613+00:00
-- url     : https://prove2.me/theorems/e591d454-ca53-578c-ad40-c9bd5906764a
-- title:
--   Auto: aux standard Bump Multiplier leibniz Term
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this bounds one weighted Leibniz summand in
--   the high-order Fourier-multiplier estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4468-L4500
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4468-L4500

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

theorem Auto.aux_standardBumpMultiplier_leibnizTerm (m N i : ℕ) (hN : 3 ≤ N) (hi : i ≤ N)
    (xi : ℝ) (hxi : |xi| ≤ 1) :
    ‖(N.choose i : ℂ) *
        iteratedDeriv i
          (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) xi *
        iteratedDeriv (N - i)
          (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤
      (N.choose i : ℝ) * (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 4 * N) := by sorry
