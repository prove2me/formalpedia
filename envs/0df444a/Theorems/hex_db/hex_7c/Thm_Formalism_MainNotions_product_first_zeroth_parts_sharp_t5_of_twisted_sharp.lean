-- Prove2me | Theorems.hex_db.hex_7c.Thm_Formalism_MainNotions_product_first_zeroth_parts_sharp_t5_of_twisted_sharp
-- name    : Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_of_twisted_sharp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:05.39695+00:00
-- url     : https://prove2.me/theorems/db7c5729-f81d-56bf-9e48-d5e5bf70a02f
-- title:
--   product first zeroth parts: sharp t5 of twisted sharp
-- statement:
--   The product first zeroth parts construction uses the sharp t5 of twisted sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L419-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L419-L426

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
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_of_twisted_sharp (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (hE : ReferenceTupleIdentity D u) (h : TupleChainSharpColumnValuation Dx T u) :
    Conclusion5Sharp D u := by sorry
