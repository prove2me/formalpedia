-- Prove2me | Theorems.hex_f8.hex_a3.Thm_Formalism_RepresentationBoundsCohomology_card_filter_add_le_of_none
-- name    : Formalism.RepresentationBoundsCohomology.card_filter_add_le_of_none
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:19.355635+00:00
-- url     : https://prove2.me/theorems/f8a32a4a-1cb7-4f13-9086-cbb8eeecf25f
-- title:
--   Representation Bounds Cohomology: card filter add le of none
-- statement:
--   The Representation Bounds Cohomology construction uses the card filter add le of none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/CardFilterAddLeOfNone.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/CardFilterAddLeOfNone.lean#L9-L13

import Definitions.hex_21.hex_3a.Def_Formalism_WachLatticeTwists_Statement
import Definitions.hex_3b.hex_2b.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_CardFilterAddLeOfNone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology

theorem Formalism.RepresentationBoundsCohomology.card_filter_add_le_of_none {α : Type*} (p : α → Prop) [DecidablePred p]
    (s t : Multiset α) (hs : ∀ u ∈ s, ¬ p u) :
    Multiset.card ((s + t).filter p) ≤ Multiset.card t := by sorry
