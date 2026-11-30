-- Prove2me | Theorems.hex_e6.hex_7e.Thm_GlobalTheory_T_ainf_coefficient_psi_property
-- name    : GlobalTheory.T.ainf_coefficient_psi_property
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:30.597618+00:00
-- url     : https://prove2.me/theorems/e67ea195-49d3-5172-9cd5-6fcb122093e3
-- title:
--   T: ainf coefficient psi property
-- statement:
--   The T construction uses the ainf coefficient psi property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfCoefficientPsiPropertyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfCoefficientPsiPropertyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_80.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiProperty
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiPropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ainf_coefficient_psi_property : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ m : Ainf p O, m.coeff 0 ≠ 0 → ∀ z w : RL p O Λ, z * ψ (inA m) = inA m * w * ψ z → (inA m : RL p O Λ) ∣ z := by sorry
