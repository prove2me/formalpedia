-- Prove2me | Theorems.hex_f2.hex_cf.Thm_Formalism_L2_Col_RowPar_bAt_int
-- name    : Formalism.L2.Col.RowPar.bAt_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:51.835091+00:00
-- url     : https://prove2.me/theorems/f2cf2d7a-3a5f-5295-8c83-7cff3d19d5b4
-- title:
--   Row Par: b At int
-- statement:
--   The Row Par construction uses the b At int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L78-L82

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

theorem Formalism.L2.Col.RowPar.bAt_int (n : ℕ) : ∃ z : ℤ, (of P).bAt n = z := by sorry
