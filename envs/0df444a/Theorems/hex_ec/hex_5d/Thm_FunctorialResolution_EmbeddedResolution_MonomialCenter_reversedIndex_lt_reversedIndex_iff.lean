-- Prove2me | Theorems.hex_ec.hex_5d.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_reversedIndex_lt_reversedIndex_iff
-- name    : FunctorialResolution.EmbeddedResolution.MonomialCenter.reversedIndex_lt_reversedIndex_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:10:35.633698+00:00
-- url     : https://prove2.me/theorems/ec5db41c-a4aa-56e6-a488-e9bf1e47af33
-- title:
--   Monomial Center: reversed Index lt reversed Index iff
-- statement:
--   The Monomial Center construction uses the reversed Index lt reversed Index iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L68-L73

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_32.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LexOrderEncoding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MonomialCenter

theorem FunctorialResolution.EmbeddedResolution.MonomialCenter.reversedIndex_lt_reversedIndex_iff {n : ℕ} (j j' : Fin n) :
    reversedIndex n j < reversedIndex n j' ↔ j' < j := by sorry
