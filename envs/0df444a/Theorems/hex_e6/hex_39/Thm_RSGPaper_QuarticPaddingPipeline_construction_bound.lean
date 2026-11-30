-- Prove2me | Theorems.hex_e6.hex_39.Thm_RSGPaper_QuarticPaddingPipeline_construction_bound
-- name    : RSGPaper.QuarticPaddingPipeline.construction_bound
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:06:02.472845+00:00
-- url     : https://prove2.me/theorems/e639b88b-77d4-5d14-9b15-1d69871cda71
-- title:
--   Fourth-root time bound for constructing the padded input
-- statement:
--   The polynomial preparation time, input-encoding overhead, and padding-machine running time together have a fourth-root exponential envelope as a function of formula size.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticPaddingPipeline.construction_bound :
RSGPaper.TimeEnvelope.Bounded (1 / 4) fun (w : RSGRecognition.Word) =>
  ↑(Polynomial.eval (List.length w) RSGPaper.QuarticPaddingPipeline.prepCode.time +
        (2 * List.length (RSGPaper.QuarticPaddingPipeline.inputEncoder w) + 2) +
      RSGPaper.QuarticPaddingMachine.time (RSGPaper.QuarticPaddingPipeline.count w) w) := by sorry
