-- Prove2me | Theorems.hex_e0.hex_d2.Thm_GlobalTheory_fractionRing_tensor_eq_zero_of_points
-- name    : GlobalTheory.fractionRing_tensor_eq_zero_of_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:13.146295+00:00
-- url     : https://prove2.me/theorems/e0d2bca3-1b77-4913-882a-4fd3c61d0cd2
-- title:
--   Global Theory: fraction Ring tensor eq zero of points
-- statement:
--   The Global Theory construction uses the fraction Ring tensor eq zero of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPointsSeparate.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPointsSeparate.lean#L30-L44

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.fractionRing_tensor_eq_zero_of_points (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (C' : Type) [CommRing C'] [Algebra R C']
    (h' : ∀ a : C', (∀ ψ : C' →ₐ[R] K, ψ a = 0) → a = 0) (w : K ⊗[R] C')
    (hw : ∀ ψ : C' →ₐ[R] K, Algebra.TensorProduct.productMap (AlgHom.id R K) ψ w = 0) :
    w = 0 := by sorry
