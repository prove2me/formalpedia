-- Prove2me | Theorems.hex_f2.hex_94.Thm_GlobalTheory_T_symplectic_period_matrix_integrality
-- name    : GlobalTheory.T.symplectic_period_matrix_integrality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:37:56.192034+00:00
-- url     : https://prove2.me/theorems/f29497ca-648a-4ea9-8495-00811399916c
-- title:
--   T: symplectic period matrix integrality
-- statement:
--   The T construction uses the symplectic period matrix integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SymplecticPeriodMatrixIntegralityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SymplecticPeriodMatrixIntegralityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_67.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegrality
import Definitions.hex_60.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegralityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplectic_period_matrix_integrality : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → ∀ (g : ℕ) (Ht Bt : Matrix (Fin g) (Fin g ⊕ Fin g) R) (E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (cp : R), cp ≠ 0 → Eᵀ = -E → IsUnit E.det → Btᵀ * Ht - Htᵀ * Bt = cp • E → let φ := algebraMap R C; let intg : (Fin g → C) → Prop := fun w => ∀ k, v (w k) ≤ 1; let hb : Matrix (Fin g ⊕ Fin g) (Fin g) C := ((Eᵀ)⁻¹ * Htᵀ).map φ; v (φ (Matrix.fromRows Ht Bt).det) = v (φ cp) ^ g ∧ (∀ x : Fin g ⊕ Fin g → C, ((Ht.map φ) *ᵥ x = 0 ∧ intg ((Bt.map φ) *ᵥ x)) ↔ ∃ w, intg w ∧ x = (φ cp)⁻¹ • (hb *ᵥ w)) ∧ (∀ w, intg w → ∃ x : Fin g ⊕ Fin g → C, (Ht.map φ) *ᵥ x = w ∧ (Bt.map φ) *ᵥ x = 0) ∧ (∀ l : Fin g ⊕ Fin g → R, cp • l ∈ Submodule.span R (Set.range fun k => Matrix.fromRows Ht Bt k)) := by sorry
