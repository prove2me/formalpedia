-- Prove2me | Theorems.hex_e0.hex_f8.Thm_Auto_aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite
-- name    : Auto.aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:12.323218+00:00
-- url     : https://prove2.me/theorems/e0f8638b-b673-4da9-92f9-27e68a4f5d72
-- title:
--   Auto: aux fourier standard Bump Complex Finite Density eq standard Bump Finite
-- statement:
--   For `Auto.standardBumpProperties`, this identifies each finite
--    standard-bump product as
--   the Fourier transform of its complex physical-side convolution density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1667-L1681
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1667-L1681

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

theorem Auto.aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite (n : ℕ) (x : ℝ) :
    𝓕 (aux_standardBumpComplexFiniteDensity n) x = (standardBumpFinite n x : ℂ) := by sorry
