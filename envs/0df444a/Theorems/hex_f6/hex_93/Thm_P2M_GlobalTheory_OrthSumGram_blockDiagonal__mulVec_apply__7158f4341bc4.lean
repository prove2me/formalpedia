-- Prove2me | Theorems.hex_f6.hex_93.Thm_P2M_GlobalTheory_OrthSumGram_blockDiagonal__mulVec_apply__7158f4341bc4
-- name    : P2M_GlobalTheory_OrthSumGram_blockDiagonal__mulVec_apply__7158f4341bc4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:17.816135+00:00
-- url     : https://prove2.me/theorems/f6930bb8-7468-53f6-9d45-cfbd726f28b6
-- title:
--   P2 M Global Theory Orth Sum Gram block Diagonal  mul Vec apply  7158f4341bc4: P2 M Global Theory Orth Sum Gram block Diagonal  mul Vec apply  7158f4341bc4
-- statement:
--   The P2 M Global Theory Orth Sum Gram block Diagonal  mul Vec apply  7158f4341bc4 construction uses the P2 M Global Theory Orth Sum Gram block Diagonal  mul Vec apply  7158f4341bc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalMulVecApply.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalMulVecApply.lean#L9-L19

import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.OrthSumGram
open Matrix

theorem P2M_GlobalTheory_OrthSumGram_blockDiagonal__mulVec_apply__7158f4341bc4 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) (u : (Σ i, Fin (n i)) → ℂ) (i : ι) (j : Fin (n i)) :
    (blockDiagonal' M *ᵥ u) ⟨i, j⟩ = (M i *ᵥ fun l => u ⟨i, l⟩) j := by sorry

alias «GlobalTheory».«OrthSumGram».«blockDiagonal'_mulVec_apply'» := P2M_GlobalTheory_OrthSumGram_blockDiagonal__mulVec_apply__7158f4341bc4
