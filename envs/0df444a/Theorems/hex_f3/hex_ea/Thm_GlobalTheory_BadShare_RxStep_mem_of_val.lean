-- Prove2me | Theorems.hex_f3.hex_ea.Thm_GlobalTheory_BadShare_RxStep_mem_of_val
-- name    : GlobalTheory.BadShare.RxStep.mem_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:28:26.439485+00:00
-- url     : https://prove2.me/theorems/f3eae64e-9e46-4ff7-ab54-25f09d54ab9e
-- title:
--   Rx Step: mem of val
-- statement:
--   The Rx Step construction uses the mem of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankLeRootExchange.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankLeRootExchange.lean#L123-L129

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.RxStep.mem_of_val (L : Lev g N) (u : GG g N) (D : Matrix (Fin N) (Fin N) (ZMod g)) (hu : u.val = 1 + D)
    (h1 : ∀ a b, b ≤ a → D a b = 0)
    (h2 : ∀ a b : Fin N, L.s ≤ a → (a : ℕ) < L.s + L.k → (b : ℕ) = L.s + L.k → D a b = 0) : L.Mem u := by sorry
