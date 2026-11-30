-- Prove2me | Theorems.hex_f0.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_one_lipschitz
-- name    : Auto.aux_standardBumpFiniteDensity_one_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:01.624474+00:00
-- url     : https://prove2.me/theorems/f06ac649-54c9-5404-be5a-3827da23c988
-- title:
--   Auto: aux standard Bump Finite Density one lipschitz
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the first
--   finite density has global Lipschitz constant eight.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1111-L1172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1111-L1172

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

theorem Auto.aux_standardBumpFiniteDensity_one_lipschitz (x y : ℝ) :
    |aux_standardBumpFiniteDensity 1 x - aux_standardBumpFiniteDensity 1 y| ≤
      (8 : ℝ) * |x - y| := by sorry
