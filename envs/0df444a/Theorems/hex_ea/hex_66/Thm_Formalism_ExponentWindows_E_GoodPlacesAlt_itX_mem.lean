-- Prove2me | Theorems.hex_ea.hex_66.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_itX_mem
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.itX_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:32:25.713065+00:00
-- url     : https://prove2.me/theorems/ea66d398-c468-5371-a310-f37571906734
-- title:
--   Good Places Alt: it X mem
-- statement:
--   The Good Places Alt construction uses the it X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L90-L101

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.itX_mem (B : Base O) (hl : 1 ≤ B.ℓ) (h : B.E3) (s : ℕ) :
    (⇑B.φ)^[s] X ∈ Ideal.span {B.lc, (X : PowerSeries O) ^ (B.ℓ ^ s)} := by sorry
