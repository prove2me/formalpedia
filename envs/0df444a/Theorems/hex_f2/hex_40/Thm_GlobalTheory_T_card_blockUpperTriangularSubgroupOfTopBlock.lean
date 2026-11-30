-- Prove2me | Theorems.hex_f2.hex_40.Thm_GlobalTheory_T_card_blockUpperTriangularSubgroupOfTopBlock
-- name    : GlobalTheory.T.card_blockUpperTriangularSubgroupOfTopBlock
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:36.402307+00:00
-- url     : https://prove2.me/theorems/f240005b-1be8-51ee-8449-10961aa9d944
-- title:
--   T: card block Upper Triangular Subgroup Of Top Block
-- statement:
--   The T construction uses the card block Upper Triangular Subgroup Of Top Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlockStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlockStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlock
import Mathlib
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Definitions.hex_c7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.DIV GlobalTheory.ParIndex
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_blockUpperTriangularSubgroupOfTopBlock : ∀ (κ : Type) [Field κ] [Finite κ] (n r t : ℕ) (hr : r ≤ n), n = r + t → ∀ H : Subgroup (GL (Fin r) κ), Nat.card (GlobalTheory.ParIndex.parSub hr H) = Nat.card H * Nat.card (GL (Fin t) κ) * Nat.card κ ^ (r * t) := by sorry
