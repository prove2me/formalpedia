-- Prove2me | Theorems.hex_e2.hex_e7.Thm_Formalism_L2_Col_chiAt_coefMap
-- name    : Formalism.L2.Col.chiAt_coefMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:21.826149+00:00
-- url     : https://prove2.me/theorems/e2e7ecd4-9a64-5b7d-93b6-75f6e8f46a29
-- title:
--   Col: chi At coef Map
-- statement:
--   The Col construction uses the chi At coef Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L264-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L264-L268

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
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
open Formalism.BasicNotions Formalism.L2.DIV
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
variable {X L ι}
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.chiAt_coefMap (w : {w // w ∈ Pr.vGs}) (s : ℕ) :
    chiAt (Ch.coefMap (L := L) (ι := ι)) w s = (Units.map ι.toMonoidHom).comp (chiAt Ch w s) := by sorry
