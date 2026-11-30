-- Prove2me | Theorems.hex_ed.hex_bf.Thm_Formalism_MainNotions_product_first_zeroth_parts_detShift_wSh
-- name    : Formalism.MainNotions.product_first_zeroth_parts.detShift_wSh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:40:39.914366+00:00
-- url     : https://prove2.me/theorems/edbf58c5-6306-5010-a043-a4d8e35184e0
-- title:
--   product first zeroth parts: det Shift w Sh
-- statement:
--   The product first zeroth parts construction uses the det Shift w Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ProductFirstZerothParts.lean#L445-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ProductFirstZerothParts.lean#L445-L446

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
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
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.MainNotions.product_first_zeroth_parts.detShift_wSh {n : ℕ} (l : DomWeight n) (c : ℤ) (hn : 0 < n) : (wSh l c).detShift = l.detShift - c := by sorry
