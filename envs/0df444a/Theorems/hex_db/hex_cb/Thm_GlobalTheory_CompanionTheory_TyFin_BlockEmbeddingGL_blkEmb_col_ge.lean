-- Prove2me | Theorems.hex_db.hex_cb.Thm_GlobalTheory_CompanionTheory_TyFin_BlockEmbeddingGL_blkEmb_col_ge
-- name    : GlobalTheory.CompanionTheory.TyFin.BlockEmbeddingGL.blkEmb_col_ge
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:07:11.833257+00:00
-- url     : https://prove2.me/theorems/dbcb8f6c-4609-4764-b6d5-9a881f218aa5
-- title:
--   Block Embedding GL: blk Emb col ge
-- statement:
--   The Block Embedding GL construction uses the blk Emb col ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockEmbeddingGLInverse.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockEmbeddingGLInverse.lean#L28-L31

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c3.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColGeR
import Definitions.hex_cf.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockEmbeddingGLInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin GlobalTheory.CompanionTheory.TyFin.ColStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.BlockEmbeddingGL
variable (K : Type) [Field K]

theorem GlobalTheory.CompanionTheory.TyFin.BlockEmbeddingGL.blkEmb_col_ge {d j : ℕ} (A : Matrix (Fin j) (Fin j) K) (i l : Fin d)
    (hl : j ≤ (l : ℕ)) : blkEmb K d j A i l = if i = l then 1 else 0 := by sorry
