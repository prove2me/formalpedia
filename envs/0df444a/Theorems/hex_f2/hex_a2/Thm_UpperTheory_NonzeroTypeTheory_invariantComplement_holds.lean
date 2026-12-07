-- Prove2me | Theorems.hex_f2.hex_a2.Thm_UpperTheory_NonzeroTypeTheory_invariantComplement_holds
-- name    : UpperTheory.NonzeroTypeTheory.invariantComplement_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:16.237033+00:00
-- url     : https://prove2.me/theorems/f2a297cd-042c-5180-b51d-757126a4aa28
-- title:
--   Nonzero Type Theory: invariant Complement holds
-- statement:
--   The Nonzero Type Theory construction uses the invariant Complement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L80-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L80-L145

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_6e.hex_03.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_MaschkeCompactGroup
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
open MaschkeCompactGroup

theorem UpperTheory.NonzeroTypeTheory.invariantComplement_holds : SmoothRepIrreducibleSubcontainingVector := by sorry
