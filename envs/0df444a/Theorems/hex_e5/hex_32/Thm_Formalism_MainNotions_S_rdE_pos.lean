-- Prove2me | Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
-- name    : Formalism.MainNotions.S.rdE_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:21.005648+00:00
-- url     : https://prove2.me/theorems/e532a17b-68e0-50e7-a0ed-2b8160042b56
-- title:
--   S: rd E pos
-- statement:
--   The S construction uses the rd E pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalDataRealPlace.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalDataRealPlace.lean#L48-L51

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions MeasureTheory
open scoped InnerProductSpace ComplexOrder nonZeroDivisors NumberField
variable (D : D7)

theorem Formalism.MainNotions.S.rdE_pos : 0 < D.host.rdE := by sorry
