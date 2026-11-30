-- Prove2me | Theorems.hex_e3.hex_af.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_decomp
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:02.224759+00:00
-- url     : https://prove2.me/theorems/e3afac23-a463-5809-ae9a-12cce11436b4
-- title:
--   Weight Two Polynomials: decomp
-- statement:
--   The Weight Two Polynomials construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L258-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L258-L284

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

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.decomp (Z : Matrix (Fin q → ι) (Fin q → ι) ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin q)) I J, Z (I ∘ σ) (J ∘ σ) = Z I J) :
    ((Nat.factorial q : ℕ) : ℂ) • Z = ∑ I, ∑ J, Z I J • symU I J := by sorry
