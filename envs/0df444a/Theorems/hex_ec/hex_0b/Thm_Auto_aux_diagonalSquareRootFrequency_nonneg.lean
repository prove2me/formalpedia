-- Prove2me | Theorems.hex_ec.hex_0b.Thm_Auto_aux_diagonalSquareRootFrequency_nonneg
-- name    : Auto.aux_diagonalSquareRootFrequency_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:55:20.868052+00:00
-- url     : https://prove2.me/theorems/ec0bf8d1-f8a3-5c50-baac-5d7a129a1fbf
-- title:
--   Auto: aux diagonal Square Root Frequency nonneg
-- statement:
--   Source label `Auto.diagonalSquareRoot`; auxiliary for
--   `diagonalSquareRoot_memW0` and `diagonalSquareRoot_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7844-L7858
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7844-L7858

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

theorem Auto.aux_diagonalSquareRootFrequency_nonneg {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (ξ : ℝ) :
    0 ≤ Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ) := by sorry
