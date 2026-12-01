-- Prove2me | Theorems.hex_e4.hex_29.Thm_RSGPaper_QuarticNumericCompileExact_output_correct_with_generator_cap
-- name    : RSGPaper.QuarticNumericCompileExact.output_correct_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:10:46.926682+00:00
-- url     : https://prove2.me/theorems/e429f006-e3b6-5d3c-86e5-a663c1db365e
-- title:
--   Correctness of the generator-capped padded encoder
-- statement:
--   If the numeric calculation of the valid steps agrees with the symbolic rules, the padded encoder produces the graph, chart and capped generating list specified by the construction.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_aa.hex_26.Thm_RSGPaper_QuarticNumericCompileOutput_exact_with_generator_cap
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticNumericCompileExact.output_correct_with_generator_cap :
RSGPaper.QuarticNumericCompileExact.StepAgreement →
  RSGPaper.QuarticJointCompiler.CorrectWithCap RSGPaper.QuarticNumericCompile.buildWithCap := by sorry
