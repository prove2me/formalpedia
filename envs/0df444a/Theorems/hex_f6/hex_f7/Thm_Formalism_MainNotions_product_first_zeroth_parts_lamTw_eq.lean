-- Prove2me | Theorems.hex_f6.hex_f7.Thm_Formalism_MainNotions_product_first_zeroth_parts_lamTw_eq
-- name    : Formalism.MainNotions.product_first_zeroth_parts.lamTw_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:18:10.916105+00:00
-- url     : https://prove2.me/theorems/f6f79da7-009c-5275-a38a-e5ce09bc627c
-- title:
--   product first zeroth parts: lam Tw eq
-- statement:
--   The product first zeroth parts construction uses the lam Tw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L169-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L169-L180

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.product_first_zeroth_parts.lamTw_eq (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) (hj : j ≤ D.R.m) (τ : D.what₂.Tau) :
    (T.fm u μ).lam j τ = (D.fm u).lam j τ := by sorry
