-- Prove2me | Theorems.hex_e1.hex_e0.Thm_Formalism_L2_Col_piT_coe_ne_zero
-- name    : Formalism.L2.Col.piT_coe_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:26.978832+00:00
-- url     : https://prove2.me/theorems/e1e0bd5a-054c-5b8c-b197-47429c94faa7
-- title:
--   Col: pi T coe ne zero
-- statement:
--   The Col construction uses the pi T coe ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L106-L107

import Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)

theorem Formalism.L2.Col.piT_coe_ne_zero (u : d.what₂.Word) : (d.piT u : d.host.E) ≠ 0 := by sorry
