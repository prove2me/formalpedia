-- Prove2me | Theorems.hex_f8.hex_5f.Thm_GlobalTheory_PolyTensor_phi_injective_any
-- name    : GlobalTheory.PolyTensor.phi_injective_any
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:51.92626+00:00
-- url     : https://prove2.me/theorems/f85f943a-b6c2-50cb-9a02-0028f3413a19
-- title:
--   Poly Tensor: phi injective any
-- statement:
--   The Poly Tensor construction uses the phi injective any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixAdjoinTensorUnramifiedToMatrixInjective.lean#L54-L64

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_66.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixAdjoinTensorUnramifiedToMatrixInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K) (r : ℕ)

theorem GlobalTheory.PolyTensor.phi_injective_any : Function.Injective (phi p K n γ r) := by sorry
