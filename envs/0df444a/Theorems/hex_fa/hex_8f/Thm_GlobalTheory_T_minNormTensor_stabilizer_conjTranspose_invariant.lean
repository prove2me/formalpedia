-- Prove2me | Theorems.hex_fa.hex_8f.Thm_GlobalTheory_T_minNormTensor_stabilizer_conjTranspose_invariant
-- name    : GlobalTheory.T.minNormTensor_stabilizer_conjTranspose_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:41.084948+00:00
-- url     : https://prove2.me/theorems/fa8f5316-7083-4bad-8728-e25fcdd41168
-- title:
--   T: min Norm Tensor stabilizer conj Transpose invariant
-- statement:
--   The T construction uses the min Norm Tensor stabilizer conj Transpose invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MinNormTensorStabilizerConjTransposeInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MinNormTensorStabilizerConjTransposeInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_72.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariant
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariantStatement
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

theorem GlobalTheory.T.minNormTensor_stabilizer_conjTranspose_invariant : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), IsMinVec d v → ∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v := by sorry
