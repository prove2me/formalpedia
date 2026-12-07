-- Prove2me | Theorems.hex_fc.hex_12.Thm_GlobalTheory_StdPairLoc_standardPair_frameBlocks_det_and_neg_transpose
-- name    : GlobalTheory.StdPairLoc.standardPair_frameBlocks_det_and_neg_transpose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:02:15.250679+00:00
-- url     : https://prove2.me/theorems/fc123010-14d9-5f81-92ba-3a758654094d
-- title:
--   Std Pair Loc: standard Pair frame Blocks det and neg transpose
-- statement:
--   The Std Pair Loc construction uses the standard Pair frame Blocks det and neg transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L206-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L206-L269

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil

theorem GlobalTheory.StdPairLoc.standardPair_frameBlocks_det_and_neg_transpose : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' : ℕ) (h : GL (Fin (a + a')) k),
    (blk₁ (X0 k (finSumFinEquiv (m := a) (n := a')) * (invT h).val)).det * h.val.det = (blk₂ (Y0 k (finSumFinEquiv (m := a) (n := a')) * h.val)).det ∧
    ∀ g₁ : GL (Fin a) k, ∀ g₂ : GL (Fin a') k, g₁.val = blk₁ (X0 k (finSumFinEquiv (m := a) (n := a')) * (invT h).val) →
      g₂.val = blk₂ (Y0 k (finSumFinEquiv (m := a) (n := a')) * h.val) →
      ((g₂⁻¹).val * blk₁ (Y0 k (finSumFinEquiv (m := a) (n := a')) * h.val) : Matrix (Fin a') (Fin a) k) =
        -(((g₁⁻¹).val * blk₂ (X0 k (finSumFinEquiv (m := a) (n := a')) * (invT h).val) : Matrix (Fin a) (Fin a') k))ᵀ := by sorry
