-- Prove2me | Theorems.hex_e5.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slope_inequality_constant_four
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_inequality_constant_four
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:06.913192+00:00
-- url     : https://prove2.me/theorems/e551ef97-183d-5e4d-96c2-8ba666edba1a
-- title:
--   Trace Integrality: slope inequality constant four
-- statement:
--   The Trace Integrality construction uses the slope inequality constant four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PStmtFree.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PStmtFree.lean#L14-L15

import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_inequality_constant_four (D : D7) : SlopeMaxOpenPart D 4 := by sorry
