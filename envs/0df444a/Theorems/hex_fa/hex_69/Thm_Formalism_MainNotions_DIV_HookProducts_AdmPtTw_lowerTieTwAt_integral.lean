-- Prove2me | Theorems.hex_fa.hex_69.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_lowerTieTwAt_integral
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPtTw.lowerTieTwAt_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:57.570461+00:00
-- url     : https://prove2.me/theorems/fa69e545-c730-5d92-91fb-eabcc84bee44
-- title:
--   Adm Pt Tw: lower Tie Tw At integral
-- statement:
--   The Adm Pt Tw construction uses the lower Tie Tw At integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L108-L112

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}

theorem Formalism.MainNotions.DIV.HookProducts.AdmPtTw.lowerTieTwAt_integral (h : LowerTieTwAt D T u μ) : ∃ hr : (T.fm u μ).PRat, (T.fm u μ).PtilIntegral hr := by sorry
