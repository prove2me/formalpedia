-- Prove2me | Theorems.hex_dc.hex_7c.Thm_Formalism_L2_Col_hcnt_prod_succ
-- name    : Formalism.L2.Col.hcnt_prod_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:49.494321+00:00
-- url     : https://prove2.me/theorems/dc7c666d-e9c3-5c84-a5c9-16833bd343b3
-- title:
--   Col: hcnt prod succ
-- statement:
--   The Col construction uses the hcnt prod succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L12-L19

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module

theorem Formalism.L2.Col.hcnt_prod_succ (q : ℤ) (a i : ℕ) :
    ∏ j ∈ Finset.range (i + 1), (q ^ (a + 1) - q ^ j) =
      (q ^ (a + 1) - 1) * q ^ i * ∏ j ∈ Finset.range i, (q ^ a - q ^ j) := by sorry
