-- Prove2me | Theorems.hex_f8.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockEmb_out
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockEmb_out
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:54:02.943229+00:00
-- url     : https://prove2.me/theorems/f85f5796-fe83-4262-81f4-e168b1dcf803
-- title:
--   Block Embedding Factors: block Emb out
-- statement:
--   The Block Embedding Factors construction uses the block Emb out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L59-L62

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors
open Formalism.L2.DIV GlobalTheory.FinGL
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockEmb_out (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : Fintype.card (Block b c) = d) (g : GL (Fin d) F)
    (i j : Fin r) (hij : ¬ (b i = c ∧ b j = c)) :
    ((blockEmb b c h g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j := by sorry
