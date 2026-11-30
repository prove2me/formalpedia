-- Prove2me | Theorems.hex_f9.hex_f9.Thm_P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2
-- name    : P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:34.82537+00:00
-- url     : https://prove2.me/theorems/f9f99bf5-592b-5eff-a17b-5a932a2f9db2
-- title:
--   P2 M Formalism Exponent Windows E Prim   sub X 42edd63683b2: P2 M Formalism Exponent Windows E Prim   sub X 42edd63683b2
-- statement:
--   The P2 M Formalism Exponent Windows E Prim   sub X 42edd63683b2 construction uses the P2 M Formalism Exponent Windows E Prim   sub X 42edd63683b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L504-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L504-L521

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O}

theorem P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2 (h4 : B.E4) (a : PowerSeries O) : ∃ c : PowerSeries O, B.γ a - a = X * c := by sorry

alias «Formalism».«ExponentWindows».«E».«Prim».«γ_sub_X» := P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2
