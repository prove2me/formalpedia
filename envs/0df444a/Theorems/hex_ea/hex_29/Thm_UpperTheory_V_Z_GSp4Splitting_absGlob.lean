-- Prove2me | Theorems.hex_ea.hex_29.Thm_UpperTheory_V_Z_GSp4Splitting_absGlob
-- name    : UpperTheory.V.Z.GSp4Splitting.absGlob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:25:26.368901+00:00
-- url     : https://prove2.me/theorems/ea29492d-6530-5bd5-af0c-3309b06cab49
-- title:
--   GSp4 Splitting: abs Glob
-- statement:
--   The GSp4 Splitting construction uses the abs Glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/AbsGlob.lean#L301-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/AbsGlob.lean#L301-L459

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_ae.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_AbsGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open scoped InnerProductSpace
noncomputable section
open UpperTheory.V.Z.GSp4Splitting.AbsoluteGlobal

theorem UpperTheory.V.Z.GSp4Splitting.absGlob :
    MultiFac → LieStab → ProjEx → AvgFacts → OnePlace → AbsGlob := by sorry
