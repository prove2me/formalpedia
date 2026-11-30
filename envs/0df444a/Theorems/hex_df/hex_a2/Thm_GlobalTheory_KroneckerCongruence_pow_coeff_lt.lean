-- Prove2me | Theorems.hex_df.hex_a2.Thm_GlobalTheory_KroneckerCongruence_pow_coeff_lt
-- name    : GlobalTheory.KroneckerCongruence.pow_coeff_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:35.012642+00:00
-- url     : https://prove2.me/theorems/dfa230ad-ef5a-5772-9566-de9632150601
-- title:
--   Kronecker Congruence: pow coeff lt
-- statement:
--   The Kronecker Congruence construction uses the pow coeff lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L14-L26

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {R : Type} [CommRing R]

theorem GlobalTheory.KroneckerCongruence.pow_coeff_lt (y : HahnSeries ℚ R) (N : ℚ) (hy : ∀ t, y.coeff t ≠ 0 → t < N) :
    ∀ k : ℕ, ∀ t, (y ^ (k + 1)).coeff t ≠ 0 → t < (k + 1) * N := by sorry
