-- Prove2me | Theorems.hex_f5.hex_5f.Thm_Auto_aux_gaussianBumpDecomposition_lambdaMinus_pos
-- name    : Auto.aux_gaussianBumpDecomposition_lambdaMinus_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:00.501895+00:00
-- url     : https://prove2.me/theorems/f55f4b67-8e34-5fde-bf13-4fcc5a3bce30
-- title:
--   Auto: aux gaussian Bump Decomposition lambda Minus pos
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the scale assumptions imply positivity of
--   lambdaMinus.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14484-L14487
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14484-L14487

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

theorem Auto.aux_gaussianBumpDecomposition_lambdaMinus_pos {muMinus lambdaMinus : ℝ}
    (hmuMinus : 0 < muMinus) (hscale : 2 * muMinus ≤ 2 * lambdaMinus) :
    0 < lambdaMinus := by sorry
