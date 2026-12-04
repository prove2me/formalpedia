-- Prove2me | Theorems.hex_f8.hex_30.Thm_Formalism_L2_Col_qsp_isOver
-- name    : Formalism.L2.Col.qsp_isOver
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:08:29.127572+00:00
-- url     : https://prove2.me/theorems/f830167b-4756-58a7-a3e9-aba13e97251d
-- title:
--   Col: qsp is Over
-- statement:
--   The Col construction uses the qsp is Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSplit.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSplit.lean#L36-L36

import Definitions.hex_73.hex_08.Def_Formalism_LocalToGlobal_Columns_TiedGlSplit
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_67.hex_90.Def_Formalism_LocalToGlobal_Columns_TwQSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E)

theorem Formalism.L2.Col.qsp_isOver (P : Pl E) : IsOver (underPl F P) P := by sorry
