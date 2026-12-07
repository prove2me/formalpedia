-- Prove2me | Theorems.hex_e9.hex_fb.Thm_GlobalTheory_T_eigenvector_fixed_by_compact_commuting
-- name    : GlobalTheory.T.eigenvector_fixed_by_compact_commuting
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:27.622169+00:00
-- url     : https://prove2.me/theorems/e9fb526b-aa10-54c5-ad61-9c3d8a6d968b
-- title:
--   T: eigenvector fixed by compact commuting
-- statement:
--   The T construction uses the eigenvector fixed by compact commuting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommutingStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommutingStatement.lean#L9-L15

import Mathlib
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommuting
import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_a4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommutingStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenvector_fixed_by_compact_commuting : ∀ (d d₁ R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (K θ : Matrix (Fin d) (Fin d) ℂ)
    (K₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (ιH : Matrix (Fin d) (Fin d₁) ℂ) (Cw : Matrix (Fin d) (Ix (R + 1) (S + 1)) ℂ)
    (C₁w : Matrix (Fin d₁) (Ix R S) ℂ) (Y : Mat R S) (x : Fin d → ℂ) (c : ℂ), c ≠ 0 →
    (∀ i, x i = c * (Cw i (.inl r₀) + Cw i (.inr s₀))) → K *ᵥ x = x → Commute K θ →
    θ * Cw = Cw * Jm (R + 1) (S + 1) → (∀ i a, Cw i (skipIx r₀ s₀ a) = (ιH * C₁w) i a) → K * ιH = ιH * K₁ →
    C₁w * NormedSpace.exp Y = K₁ * C₁w → K * Cw = Cw * NormedSpace.exp (extMat r₀ s₀ Y) := by sorry
