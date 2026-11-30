-- Prove2me | Theorems.hex_f9.hex_c4.Thm_GlobalTheory_exists_integral_block_bases_of_projectors
-- name    : GlobalTheory.exists_integral_block_bases_of_projectors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:42.027504+00:00
-- url     : https://prove2.me/theorems/f9c47cb5-e228-5d7c-9482-8727723272a1
-- title:
--   Global Theory: exists integral block bases of projectors
-- statement:
--   The Global Theory construction uses the exists integral block bases of projectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTriangularDecomposition.lean#L85-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTriangularDecomposition.lean#L85-L143

import Mathlib
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.exists_integral_block_bases_of_projectors :
    ∀ (F : Type) [Field F] (R : Subring F), IsPrincipalIdealRing R → (∀ x : F, ∃ d ∈ R, d ≠ 0 ∧ d * x ∈ R) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (e : ι → Matrix (Fin N) (Fin N) F),
    (∀ σ τ, e σ * e τ = if σ = τ then e τ else 0) → ∑ τ, e τ = 1 →
    ∃ (b : Fin N → ι) (U L : Matrix (Fin N) (Fin N) F), (∀ i j, U i j ∈ R ∧ L i j ∈ R) ∧
      (∀ s, (e (b s)).mulVec (fun i => U i s) = fun i => U i s) ∧
      ∀ r s, b r = b s → (L * U) r s = if r = s then 1 else 0 := by sorry
