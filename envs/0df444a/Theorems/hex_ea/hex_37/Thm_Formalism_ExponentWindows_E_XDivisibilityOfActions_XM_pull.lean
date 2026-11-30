-- Prove2me | Theorems.hex_ea.hex_37.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_XM_pull
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.XM_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:34:17.031816+00:00
-- url     : https://prove2.me/theorems/ea37eac5-cc7b-5ff3-96ec-be402bd70686
-- title:
--   XDivisibility Of Actions: XM pull
-- statement:
--   The XDivisibility Of Actions construction uses the XM pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L289-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L289-L292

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.XM_pull (B : Base O) {ell j M g : ℕ} (hj : j ≤ ell) (hG : B.Good j M g) :
    ((⇑B.φ)^[ell] X) ^ M ∈ Ideal.span {B.ff' ell j M g} := by sorry
