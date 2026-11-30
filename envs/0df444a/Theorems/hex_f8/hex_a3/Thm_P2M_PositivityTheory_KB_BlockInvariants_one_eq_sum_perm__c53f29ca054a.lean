-- Prove2me | Theorems.hex_f8.hex_a3.Thm_P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a
-- name    : P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:37.133326+00:00
-- url     : https://prove2.me/theorems/f8a35d6f-37e0-541d-8f93-6d97d2faa27e
-- title:
--   P2 M Positivity Theory KB Block Invariants one eq sum perm  c53f29ca054a: P2 M Positivity Theory KB Block Invariants one eq sum perm  c53f29ca054a
-- statement:
--   The P2 M Positivity Theory KB Block Invariants one eq sum perm  c53f29ca054a construction uses the P2 M Positivity Theory KB Block Invariants one eq sum perm  c53f29ca054a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L140-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorBicommutantSpan.lean#L140-L152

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

theorem P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a : (1 : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) = ∑ w, perm' 1 w := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«one_eq_sum_perm'» := P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a
