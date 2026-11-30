-- Prove2me | Theorems.hex_fe.hex_8a.Thm_P2M_GlobalTheory_ChTwoBlockDiag_chTwo_blockDiagonal__1a15e4ae4bc4
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_chTwo_blockDiagonal__1a15e4ae4bc4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:50.023854+00:00
-- url     : https://prove2.me/theorems/fe8a5694-4da3-4be2-842e-1a41f95eb304
-- title:
--   P2 M Global Theory Ch Two Block Diag ch Two block Diagonal  1a15e4ae4bc4: P2 M Global Theory Ch Two Block Diag ch Two block Diagonal  1a15e4ae4bc4
-- statement:
--   The P2 M Global Theory Ch Two Block Diag ch Two block Diagonal  1a15e4ae4bc4 construction uses the P2 M Global Theory Ch Two Block Diag ch Two block Diagonal  1a15e4ae4bc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L61-L73

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}
variable [Fintype ι]

theorem P2M_GlobalTheory_ChTwoBlockDiag_chTwo_blockDiagonal__1a15e4ae4bc4 {H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {z : E}
    (h : ∀ τ, MContDiffAt 2 (H τ) z) (hu : ∀ τ, IsUnit (H τ z).det) (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => Matrix.blockDiagonal' fun τ => H τ x) z ξ₁ η₁ ξ₂ η₂ =
      ∑ τ, chTwo (H τ) z ξ₁ η₁ ξ₂ η₂ := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«chTwo_blockDiagonal'» := P2M_GlobalTheory_ChTwoBlockDiag_chTwo_blockDiagonal__1a15e4ae4bc4
