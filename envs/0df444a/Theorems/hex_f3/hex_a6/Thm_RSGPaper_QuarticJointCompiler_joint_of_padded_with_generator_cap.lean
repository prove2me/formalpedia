-- Prove2me | Theorems.hex_f3.hex_a6.Thm_RSGPaper_QuarticJointCompiler_joint_of_padded_with_generator_cap
-- name    : RSGPaper.QuarticJointCompiler.joint_of_padded_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:11:37.188283+00:00
-- url     : https://prove2.me/theorems/f3a69413-18a2-5602-ba8b-21f0b6f2b1cd
-- title:
--   Combining padding with the generator-capped encoder
-- statement:
--   A polynomial-time encoder that produces the prescribed graph, chart and shorter generating list on padded formulas yields a joint deterministic fourth-root reduction with at most as many generators as vertices.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticJointCompiler.joint_of_padded_with_generator_cap :
∀ {build : RSGPaper.QuarticPaddingMachine.Accumulator → RSGRecognition.Word},
  OAI.MetricKMedian.Binary.Automatic.Poly build →
    RSGPaper.QuarticJointCompiler.CorrectWithCap build → RSGPaper.SubexpTransfer.JointFourthRootReductionWithGeneratorCap := by sorry
