-- Prove2me | Theorems.hex_e0.hex_eb.Thm_UpperTheory_NonzeroTypeTheory_minimalSubrepresentation_holds
-- name    : UpperTheory.NonzeroTypeTheory.minimalSubrepresentation_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:59.43762+00:00
-- url     : https://prove2.me/theorems/e0ebf680-ddd6-569e-9608-b82d892b357b
-- title:
--   Nonzero Type Theory: minimal Subrepresentation holds
-- statement:
--   The Nonzero Type Theory construction uses the minimal Subrepresentation holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SubrepresentationTransport.lean#L33-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SubrepresentationTransport.lean#L33-L86

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_96.hex_45.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SubrepresentationTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory
open SubrepresentationTransport

theorem UpperTheory.NonzeroTypeTheory.minimalSubrepresentation_holds : SmoothRepMinimalSubrepresentation := by sorry
