-- Prove2me | Theorems.hex_ed.hex_85.Thm_Formalism_L2_Col_RowPar_sgHC_int
-- name    : Formalism.L2.Col.RowPar.sgHC_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:29.023923+00:00
-- url     : https://prove2.me/theorems/ed856e43-5bb8-5720-bad2-57817df8b7bd
-- title:
--   Row Par: sg HC int
-- statement:
--   The Row Par construction uses the sg HC int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L239-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L239-L256

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)

theorem Formalism.L2.Col.RowPar.sgHC_int (n : ℕ) : ∃ z : ℤ, (of P).sgHC n = z := by sorry
