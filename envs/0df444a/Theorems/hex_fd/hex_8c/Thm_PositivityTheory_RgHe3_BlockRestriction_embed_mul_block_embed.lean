-- Prove2me | Theorems.hex_fd.hex_8c.Thm_PositivityTheory_RgHe3_BlockRestriction_embed_mul_block_embed
-- name    : PositivityTheory.RgHe3.BlockRestriction.embed_mul_block_embed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:04:21.748616+00:00
-- url     : https://prove2.me/theorems/fd8c77a3-6f76-541a-8ff1-61824e5196b4
-- title:
--   Block Restriction: embed mul block embed
-- statement:
--   The Block Restriction construction uses the embed mul block embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L99-L101

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.BlockRestriction
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
variable {n : ℕ}

theorem PositivityTheory.RgHe3.BlockRestriction.embed_mul_block_embed (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    emb e Y * blk0 e X = blk0 e (Y * X) := by sorry
