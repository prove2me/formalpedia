-- Prove2me | Theorems.hex_f3.hex_0a.Thm_Formalism_ExponentWindows_order_map_toNat_of_isDistinguishedAt
-- name    : Formalism.ExponentWindows.order_map_toNat_of_isDistinguishedAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:38:04.907822+00:00
-- url     : https://prove2.me/theorems/f30a66e7-0397-5d89-b012-206329a3cd9a
-- title:
--   Exponent Windows: order map to Nat of is Distinguished At
-- statement:
--   The Exponent Windows construction uses the order map to Nat of is Distinguished At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L23-L28

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.order_map_toNat_of_isDistinguishedAt {I : Ideal O} (hI : I ≠ ⊤) {E : Polynomial O}
    (hE : E.IsDistinguishedAt I) :
    ((E : PowerSeries O).map (Ideal.Quotient.mk I)).order.toNat = E.natDegree := by sorry
