-- Prove2me | Theorems.hex_fb.hex_53.Thm_PositivityTheory_KB_BlockInvariants_WeightOneEmbedding_comm_left
-- name    : PositivityTheory.KB.BlockInvariants.WeightOneEmbedding.comm_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:37.634128+00:00
-- url     : https://prove2.me/theorems/fb537a3f-dcfa-5575-a889-e5ec154e9e54
-- title:
--   Weight One Embedding: comm left
-- statement:
--   The Weight One Embedding construction uses the comm left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L24-L53

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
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
open PositivityTheory.KB.BlockInvariants.WeightOneEmbedding
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem PositivityTheory.KB.BlockInvariants.WeightOneEmbedding.comm_left (A : Submodule ℂ (Matrix Ω Ω ℂ)) (T : Matrix Ω Ω ℂ)
    (hT : ∀ Z : Matrix Ω Ω ℂ, (∀ a ∈ A, Z * a = a * Z) → T * Z = Z * T)
    (S : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ) (hS : ∀ a ∈ A, ∀ y, S (a * y) = a * S y)
    (y : Matrix Ω Ω ℂ) : S (T * y) = T * S y := by sorry
