-- Prove2me | Theorems.hex_ed.hex_9a.Thm_Auto_aux_standardBumpFiniteDensity_three_second_lipschitz
-- name    : Auto.aux_standardBumpFiniteDensity_three_second_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:00.225566+00:00
-- url     : https://prove2.me/theorems/ed9ab7ee-f3b3-4818-b61b-8343b0514234
-- title:
--   Auto: aux standard Bump Finite Density three second lipschitz
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the second
--   derivative of the third density is 4096-Lipschitz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2542-L2551
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2542-L2551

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

theorem Auto.aux_standardBumpFiniteDensity_three_second_lipschitz (x y : ℝ) :
    |deriv (deriv (aux_standardBumpFiniteDensity 3)) x -
      deriv (deriv (aux_standardBumpFiniteDensity 3)) y| ≤ 4096 * |x - y| := by sorry
