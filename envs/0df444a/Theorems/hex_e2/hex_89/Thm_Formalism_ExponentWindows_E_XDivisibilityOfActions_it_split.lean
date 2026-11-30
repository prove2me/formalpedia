-- Prove2me | Theorems.hex_e2.hex_89.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_split
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.it_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:45.563297+00:00
-- url     : https://prove2.me/theorems/e2891d5c-7f60-53ae-b660-353feaaaf64f
-- title:
--   XDivisibility Of Actions: it split
-- statement:
--   The XDivisibility Of Actions construction uses the it split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L266-L268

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.it_split (B : Base O) {ell j : ℕ} (h : j ≤ ell) (a : PowerSeries O) :
    (⇑B.φ)^[ell] a = (⇑B.φ)^[ell - j] ((⇑B.φ)^[j] a) := by sorry
