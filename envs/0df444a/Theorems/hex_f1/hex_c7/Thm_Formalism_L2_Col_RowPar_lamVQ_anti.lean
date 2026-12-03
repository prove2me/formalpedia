-- Prove2me | Theorems.hex_f1.hex_c7.Thm_Formalism_L2_Col_RowPar_lamVQ_anti
-- name    : Formalism.L2.Col.RowPar.lamVQ_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:26.348826+00:00
-- url     : https://prove2.me/theorems/f1c72a8c-c7e4-5bdb-8167-e94689ebf979
-- title:
--   Row Par: lam VQ anti
-- statement:
--   The Row Par construction uses the lam VQ anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L369-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L369-L377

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

theorem Formalism.L2.Col.RowPar.lamVQ_anti {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) : Antitone ((of P).lamVQ j) := by sorry
