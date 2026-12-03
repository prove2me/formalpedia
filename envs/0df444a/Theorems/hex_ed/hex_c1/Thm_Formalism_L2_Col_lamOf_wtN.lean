-- Prove2me | Theorems.hex_ed.hex_c1.Thm_Formalism_L2_Col_lamOf_wtN
-- name    : Formalism.L2.Col.lamOf_wtN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:58.540932+00:00
-- url     : https://prove2.me/theorems/edc1825a-388e-5e8b-b54d-92cf2da685d2
-- title:
--   Col: lam Of wt N
-- statement:
--   The Col construction uses the lam Of wt N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L429-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L429-L454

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

theorem Formalism.L2.Col.lamOf_wtN {R : Ranks} (P : HCParam R) {j : ℕ} (hj : j ≤ R.m) (i : Fin (R.N j)) :
    ((Examples₂.lamOf P j).w i : ℚ) = Examples₂.wtN P i.1 := by sorry
