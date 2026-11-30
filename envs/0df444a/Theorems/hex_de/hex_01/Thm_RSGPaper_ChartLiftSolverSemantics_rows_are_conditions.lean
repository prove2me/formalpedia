-- Prove2me | Theorems.hex_de.hex_01.Thm_RSGPaper_ChartLiftSolverSemantics_rows_are_conditions
-- name    : RSGPaper.ChartLiftSolverSemantics.rows_are_conditions
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T06:36:58.020312+00:00
-- url     : https://prove2.me/theorems/de017173-928f-5a74-9f9e-4929adb34b44
-- title:
--   Typed affine-chart rows express the lift conditions
-- statement:
--   A typed lift assignment solves every listed row exactly when the decoded variables satisfy the translation transport, zero, closure and edge exchange conditions.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartFactors
open RSGPaper.ChartLinearLifts RSGPaper.ChartPackedSemantics RSGPaper.ChartTransporters
open RSGPaper.ChartPackedEquations RSGPaper.ChartPackedLifts RSGPaper.ChartModelBits RSGPaper.ChartNumericInput
open RSGPaper.ChartLiftSolverSemantics

theorem RSGPaper.ChartLiftSolverSemantics.rows_are_conditions {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ) (x : Space (RSGPaper.ChartLayout.length (2 ^ ch.d) ch.r (nkernel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) n)) :
    (∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e) ↔
    LinearConditions G ch (kernel G isAdj ch mask) (chosenBase G isAdj ch) (extract G isAdj ch mask x) := by sorry
