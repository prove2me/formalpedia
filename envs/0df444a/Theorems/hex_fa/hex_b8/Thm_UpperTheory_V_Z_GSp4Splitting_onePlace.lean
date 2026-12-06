-- Prove2me | Theorems.hex_fa.hex_b8.Thm_UpperTheory_V_Z_GSp4Splitting_onePlace
-- name    : UpperTheory.V.Z.GSp4Splitting.onePlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:25:53.786825+00:00
-- url     : https://prove2.me/theorems/fab83022-851a-51e3-8b21-9b80700a8854
-- title:
--   GSp4 Splitting: one Place
-- statement:
--   The GSp4 Splitting construction uses the one Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/OnePlace.lean#L227-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/OnePlace.lean#L227-L319

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_81.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_OnePlace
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
open UpperTheory.V.Z.GSp4Splitting.OnePlaceCyclotomic

theorem UpperTheory.V.Z.GSp4Splitting.onePlace :
    CoreG → LieStab → ProjEx → AvgFacts → AvgTr → OnePlace := by sorry
