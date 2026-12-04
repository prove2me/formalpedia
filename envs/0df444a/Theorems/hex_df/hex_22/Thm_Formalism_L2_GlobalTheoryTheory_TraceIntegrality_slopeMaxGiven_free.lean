-- Prove2me | Theorems.hex_df.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slopeMaxGiven_free
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slopeMaxGiven_free
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:04.503693+00:00
-- url     : https://prove2.me/theorems/df229c08-a2a7-5894-afcf-0cbb2f446379
-- title:
--   Trace Integrality: slope Max Given free
-- statement:
--   The Trace Integrality construction uses the slope Max Given free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PStmtFree.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PStmtFree.lean#L11-L12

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slopeMaxGiven_free (D : D7) : SlopeMaxGiven D := by sorry
