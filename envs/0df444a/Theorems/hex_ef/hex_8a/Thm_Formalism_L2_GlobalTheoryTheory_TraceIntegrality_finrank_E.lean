-- Prove2me | Theorems.hex_ef.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_finrank_E
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.finrank_E
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:32.783438+00:00
-- url     : https://prove2.me/theorems/ef8abd5d-e4a6-5bde-9b85-481d0f54799f
-- title:
--   Trace Integrality: finrank E
-- statement:
--   The Trace Integrality construction uses the finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieIdx.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieIdx.lean#L11-L15

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.finrank_E (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
