-- Prove2me | Theorems.hex_f1.hex_aa.Thm_SoberonConvexBody_Tensors_diagonal_unit_is_coordinate
-- name    : SoberonConvexBody.Tensors.diagonal_unit_is_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:20.816131+00:00
-- url     : https://prove2.me/theorems/f1aa6a77-7236-5410-9607-a5525cd1d04b
-- title:
--   Tensors: diagonal unit is coordinate
-- statement:
--   A unit vector in the diagonal 1,2,4 eigenspaces has a single nonzero
--   coordinate, of square one.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L411-L433
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L411-L433

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.diagonal_unit_is_coordinate (x : E4) (lam : Real)
    (hx0 : x 0 = 0) (hn : norm x = 1)
    (h1 : (lam - 1) * x 1 = 0) (h2 : (lam - 2) * x 2 = 0)
    (h4 : (lam - 4) * x 3 = 0) :
    ∃ k : Fin 4, x = x k • coordinateVector k ∧ (x k)^2 = 1 := by sorry
