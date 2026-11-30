-- Prove2me | Theorems.hex_e5.hex_39.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_grid
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.grid
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:57:41.357635+00:00
-- url     : https://prove2.me/theorems/e5390b07-09a7-5372-b4a9-3fe23294e0a0
-- title:
--   Weight Two Polynomials: grid
-- statement:
--   The Weight Two Polynomials construction uses the grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L53-L61

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.grid {K : Type} [Fintype K] [DecidableEq K]
    (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ) (M : K → Matrix ι ι ℂ) (S : K → Finset ℂ)
    (hS : ∀ k, q < (S k).card) (h0 : ∀ c : K → ℂ, (∀ k, c k ∈ S k) → φ (tp q (∑ k, c k • M k)) = 0)
    (c : K → ℂ) : φ (tp q (∑ k, c k • M k)) = 0 := by sorry
