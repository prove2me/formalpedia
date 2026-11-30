-- Prove2me | Theorems.hex_e2.hex_39.Thm_P2M_Formalism_ExponentWindows_E_Prim___pull_sub_55c93704e24f
-- name    : P2M_Formalism_ExponentWindows_E_Prim___pull_sub_55c93704e24f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:20.614657+00:00
-- url     : https://prove2.me/theorems/e239ce6a-e941-5609-82a1-87344bbbce7a
-- title:
--   P2 M Formalism Exponent Windows E Prim   pull sub 55c93704e24f: P2 M Formalism Exponent Windows E Prim   pull sub 55c93704e24f
-- statement:
--   The P2 M Formalism Exponent Windows E Prim   pull sub 55c93704e24f construction uses the P2 M Formalism Exponent Windows E Prim   pull sub 55c93704e24f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L544-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L544-L607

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
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]

theorem P2M_Formalism_ExponentWindows_E_Prim___pull_sub_55c93704e24f (L : Lat B n V) (h3 : B.E3) (h4 : B.E4) (h9 : L.P9) (i : ZMod n) (k : ℕ)
    {p : V} (hp : p ∈ L.pull i k) : L.γ (i + (k : ZMod n)) p - p ∈ sm X (L.pull i k) := by sorry

alias «Formalism».«ExponentWindows».«E».«Prim».«γ_pull_sub» := P2M_Formalism_ExponentWindows_E_Prim___pull_sub_55c93704e24f
