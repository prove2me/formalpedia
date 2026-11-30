-- Prove2me | Theorems.hex_ff.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_pow_mul
-- name    : Formalism.MainNotions.LeviCoordinates.cn_two_pow_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:17.616852+00:00
-- url     : https://prove2.me/theorems/ffcb4d4e-58f6-5a0e-934c-9b9402ca00e7
-- title:
--   Levi Coordinates: cn two pow mul
-- statement:
--   The Levi Coordinates construction uses the cn two pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L16-L19

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_two_pow_mul (q : ℕ) {B : ℝ} : (2 : ℝ≥0∞) ^ q * ENNReal.ofReal (B / 2 ^ q) = ENNReal.ofReal B := by sorry
