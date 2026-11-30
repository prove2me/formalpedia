-- Prove2me | Theorems.hex_f4.hex_c4.Thm_GlobalTheory_T_exists_rat_linear_param_blockDiag_kernel
-- name    : GlobalTheory.T.exists_rat_linear_param_blockDiag_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:36:18.182121+00:00
-- url     : https://prove2.me/theorems/f4c49fd1-51fd-4be1-ac06-80eeb01e0f8f
-- title:
--   T: exists rat linear param block Diag kernel
-- statement:
--   The T construction uses the exists rat linear param block Diag kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatLinearParamBlockDiagKernelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernel
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rat_linear_param_blockDiag_kernel : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsQGroup Γ → e * e = e → ∃ c : ι × ι → ι × ι → ℚ, (∀ X : Matrix ι ι ℂ, 1 + linExt c X ∈ Γ ∧ e.map (algebraMap ℚ ℂ) * linExt c X * (1 - e.map (algebraMap ℚ ℂ)) = linExt c X) ∧ ∀ ε : Matrix ι ι ℂ, 1 + ε ∈ Γ → e.map (algebraMap ℚ ℂ) * ε * (1 - e.map (algebraMap ℚ ℂ)) = ε → linExt c ε = ε := by sorry
