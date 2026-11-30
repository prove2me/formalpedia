-- Prove2me | Theorems.hex_e9.hex_53.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b
-- name    : P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:39.386737+00:00
-- url     : https://prove2.me/theorems/e9530b0c-658f-553f-af2b-55b3c5d53046
-- title:
--   P2 M Formalism Exponent Windows E XDivisibility Of Actions   sub pull 9af6aac5b10b: P2 M Formalism Exponent Windows E XDivisibility Of Actions   sub pull 9af6aac5b10b
-- statement:
--   The P2 M Formalism Exponent Windows E XDivisibility Of Actions   sub pull 9af6aac5b10b construction uses the P2 M Formalism Exponent Windows E XDivisibility Of Actions   sub pull 9af6aac5b10b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L93-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L93-L119

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b (h3 : B.E3) (h4 : B.E4) {i : ZMod n} (h9 : L.GamN i) (k : ℕ) {v : V}
    (hv : v ∈ L.pull i k) :
    L.γ (i + (k : ZMod n)) v - v ∈ sm X (L.pull i k) := by sorry

alias «Formalism».«ExponentWindows».«E».«XDivisibilityOfActions».«γ_sub_pull» := P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b
