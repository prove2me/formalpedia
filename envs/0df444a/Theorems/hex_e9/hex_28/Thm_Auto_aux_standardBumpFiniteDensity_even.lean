-- Prove2me | Theorems.hex_e9.hex_28.Thm_Auto_aux_standardBumpFiniteDensity_even
-- name    : Auto.aux_standardBumpFiniteDensity_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:48:53.569654+00:00
-- url     : https://prove2.me/theorems/e9283fff-7731-51d3-b74e-7f190540005b
-- title:
--   Auto: aux standard Bump Finite Density even
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this propagates evenness to every finite physical-side
--   density, allowing forward Fourier inversion to be used without reflection.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2788-L2797
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2788-L2797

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

theorem Auto.aux_standardBumpFiniteDensity_even (n : ℕ) (x : ℝ) :
    aux_standardBumpFiniteDensity n (-x) = aux_standardBumpFiniteDensity n x := by sorry
