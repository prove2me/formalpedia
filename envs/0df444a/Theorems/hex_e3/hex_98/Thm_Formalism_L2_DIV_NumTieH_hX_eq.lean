-- Prove2me | Theorems.hex_e3.hex_98.Thm_Formalism_L2_DIV_NumTieH_hX_eq
-- name    : Formalism.L2.DIV.NumTieH.hX_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:14.547146+00:00
-- url     : https://prove2.me/theorems/e3989acc-c654-5894-a7b0-a8393d2472a0
-- title:
--   Num Tie H: h X eq
-- statement:
--   The Num Tie H construction uses the h X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L203-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L203-L212

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)

theorem Formalism.L2.DIV.NumTieH.hX_eq (C : ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) :
    (ofRecord D L Del h0).hX C j = DV.L6lo D L C j := by sorry
