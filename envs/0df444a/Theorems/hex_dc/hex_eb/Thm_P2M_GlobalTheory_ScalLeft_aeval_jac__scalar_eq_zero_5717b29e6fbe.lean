-- Prove2me | Theorems.hex_dc.hex_eb.Thm_P2M_GlobalTheory_ScalLeft_aeval_jac__scalar_eq_zero_5717b29e6fbe
-- name    : P2M_GlobalTheory_ScalLeft_aeval_jac__scalar_eq_zero_5717b29e6fbe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:43.0836+00:00
-- url     : https://prove2.me/theorems/dceb9534-ef39-5662-9ff7-5e3842748831
-- title:
--   P2 M Global Theory Scal Left aeval jac  scalar eq zero 5717b29e6fbe: P2 M Global Theory Scal Left aeval jac  scalar eq zero 5717b29e6fbe
-- statement:
--   The P2 M Global Theory Scal Left aeval jac  scalar eq zero 5717b29e6fbe construction uses the P2 M Global Theory Scal Left aeval jac  scalar eq zero 5717b29e6fbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L283-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L283-L359

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_ScalLeft_aeval_jac__scalar_eq_zero_5717b29e6fbe : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (m : Type) [Fintype m] [DecidableEq m] (e : Fin 1 ⊕ m ≃ Fin (u + v)) (ϖ : kˣ), Polynomial.aeval (jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) ((Polynomial.X - Polynomial.C (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ)) * (Polynomial.X - Polynomial.C (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ))) = 0 := by sorry

alias «GlobalTheory».«ScalLeft».«aeval_jac₂_scalar_eq_zero» := P2M_GlobalTheory_ScalLeft_aeval_jac__scalar_eq_zero_5717b29e6fbe
