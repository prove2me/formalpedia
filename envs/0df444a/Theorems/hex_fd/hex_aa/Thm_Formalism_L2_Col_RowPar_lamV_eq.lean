-- Prove2me | Theorems.hex_fd.hex_aa.Thm_Formalism_L2_Col_RowPar_lamV_eq
-- name    : Formalism.L2.Col.RowPar.lamV_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:18.228122+00:00
-- url     : https://prove2.me/theorems/fdaafa7a-a534-5487-a413-8285c397a366
-- title:
--   Row Par: lam V eq
-- statement:
--   The Row Par construction uses the lam V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L406-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L406-L408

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

theorem Formalism.L2.Col.RowPar.lamV_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) :
    ((((of P).lamV j).w i : ℤ) : ℚ) = (of P).lamVQ j i := by sorry
