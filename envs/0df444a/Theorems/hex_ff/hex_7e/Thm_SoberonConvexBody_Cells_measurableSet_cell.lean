-- Prove2me | Theorems.hex_ff.hex_7e.Thm_SoberonConvexBody_Cells_measurableSet_cell
-- name    : SoberonConvexBody.Cells.measurableSet_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:42.336139+00:00
-- url     : https://prove2.me/theorems/ff7edd48-ce2e-54c4-9d15-66e73627e087
-- title:
--   Cells: measurable Set cell
-- statement:
--   Each cell is a finite intersection of measurable halfspaces.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L63-L81
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L63-L81

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.measurableSet_cell (c : HyperplaneCfg) (s : Walsh4.Pattern) :
    MeasurableSet (cell c s) := by sorry
