-- Prove2me | Theorems.hex_f5.hex_68.Thm_P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e
-- name    : P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:37.994295+00:00
-- url     : https://prove2.me/theorems/f568b4a0-b050-5e51-b7ca-a1c48319d527
-- title:
--   P2 M Positivity Theory KB Block Invariants perm  mul c864e027379e: P2 M Positivity Theory KB Block Invariants perm  mul c864e027379e
-- statement:
--   The P2 M Positivity Theory KB Block Invariants perm  mul c864e027379e construction uses the P2 M Positivity Theory KB Block Invariants perm  mul c864e027379e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L101-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L101-L121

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
open WeightOneEmbedding
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e (σ τ : Equiv.Perm (Fin q)) (w v : Fin q → W) :
    (perm' (m := m) σ w) * perm' τ v = if v = w ∘ σ then perm' (σ * τ) w else 0 := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«perm'_mul» := P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e
