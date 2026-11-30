-- Prove2me | Theorems.hex_f6.hex_b2.Thm_RSGPaper_QuarticNumericCompileExact_output_correct
-- name    : RSGPaper.QuarticNumericCompileExact.output_correct
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:56:01.424163+00:00
-- url     : https://prove2.me/theorems/f6b2fe0f-3804-5db7-aafe-568ea75f1368
-- title:
--   Correctness of the padded quartic compiler
-- statement:
--   If the padded input compiler emits the correct ordered step schedule for every formula, its joint output has exactly the graph, chart, and generator encodings of the typed fourth-root construction.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericCompileExact.output_correct :
RSGPaper.QuarticNumericCompileExact.StepAgreement →
  RSGPaper.QuarticJointCompiler.Correct RSGPaper.QuarticNumericCompile.build := by sorry
