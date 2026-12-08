-- Prove2me | Theorems.hex_e2.hex_27.Thm_Prove2MeWaringGapSymmetry_both_counterexamples
-- name    : Prove2MeWaringGapSymmetry.both_counterexamples
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:53.505488+00:00
-- url     : https://prove2.me/theorems/e227b5f9-6c55-5f00-92bb-17331b062339
-- title:
--   Uniform stable gap sets at exponents 64 and 128
-- statement:
--   For either exponent 64 or 128, the complete stable positive-gap set is a duplicate-free finite list B with largest element F. It contains two reflected positive gaps t and F−t with t<F, and F+1 is strictly smaller than twice the number of gaps. [Original source](https://arxiv.org/html/2404.08193v2#S10.Thmtheorem1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/benfield-lippard-waring-gap-symmetry/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/benfield-lippard-waring-gap-symmetry/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/WaringGapSymmetryUniform.lean)
-- source:
--   Benfield and Lippard, Integers That Are Not the Sum of Positive Powers, Conjectures 10.1 and 10.2, https://arxiv.org/html/2404.08193v2#S10.Thmtheorem1

import Definitions.hex_91.hex_c4.Def_Prove2MeWaringGapSymmetry

open Prove2MeWaringGapSymmetry

open scoped BigOperators

theorem Prove2MeWaringGapSymmetry.both_counterexamples (e : ℕ) (_he : e = 64 ∨ e = 128) :
    ∃ (F t : ℕ) (B : List ℕ),
      Stabilizes e B ∧ B.Nodup ∧ F ∈ B ∧ (∀ n ∈ B, n ≤ F) ∧
        t < F ∧ t ∈ B ∧ F-t ∈ B ∧ F+1 < 2*B.length := by sorry
