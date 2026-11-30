-- Prove2me | Theorems.hex_e0.hex_66.Thm_GlobalTheory_CompanionTheory_LeibPhi_IotaProj_glEmbMat_last_castSucc
-- name    : GlobalTheory.CompanionTheory.LeibPhi.IotaProj.glEmbMat_last_castSucc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:33:00.861318+00:00
-- url     : https://prove2.me/theorems/e06621a9-276f-59b4-885a-c18e72b52c19
-- title:
--   Iota Proj: gl Emb Mat last cast Succ
-- statement:
--   The Iota Proj construction uses the gl Emb Mat last cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjEmbeddingCompat.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicProjEmbeddingCompat.lean#L33-L35

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_55.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.IotaProj

theorem GlobalTheory.CompanionTheory.LeibPhi.IotaProj.glEmbMat_last_castSucc (k : Type) [Field k] (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (b : Fin n) :
    glEmbMat k n A (Fin.last n) (Fin.castSucc b) = 0 := by sorry
