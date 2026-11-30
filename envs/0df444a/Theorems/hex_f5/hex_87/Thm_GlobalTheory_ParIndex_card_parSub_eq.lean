-- Prove2me | Theorems.hex_f5.hex_87.Thm_GlobalTheory_ParIndex_card_parSub_eq
-- name    : GlobalTheory.ParIndex.card_parSub_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:15:05.832589+00:00
-- url     : https://prove2.me/theorems/f587630b-4b67-528a-b698-a8af5a0a5424
-- title:
--   Par Index: card par Sub eq
-- statement:
--   The Par Index construction uses the card par Sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlock.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlock.lean#L98-L104

import Mathlib
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [Field κ] {r t : ℕ}

theorem GlobalTheory.ParIndex.card_parSub_eq (hr : r ≤ r + t) (H : Subgroup (GL (Fin r) κ)) [Finite κ] :
    Nat.card (parSub hr H) = Nat.card H * Nat.card (GL (Fin t) κ) * Nat.card κ ^ (r * t) := by sorry
