-- Prove2me | Theorems.hex_ff.hex_90.Thm_SymQStab_Expect_smul
-- name    : SymQStab.Expect.smul
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:02.954976+00:00
-- url     : https://prove2.me/theorems/ff90a889-c2d5-54ad-a7b6-f2924e06b671
-- title:
--   The uniform average expect is homogeneous in the scalar
-- statement:
--   ## The uniform average is homogeneous
--
--   **Toolkit lemma.** For every scalar $c$ and every function $f$ on the cube,
--
--   $$\mathbb{E}[c \cdot f] = c \cdot \mathbb{E}[f].$$
--
--   Together with additivity this gives linearity of the average, which is what lets the two $q = 9$ potentials be exchanged: the pointwise identity $F_9 = 256\,S_9 - 1$ is pushed through the average in the card `SymQStab.Nine.f9IffSq9`. The upstream donor is `YuQ9.Bridge.expect_smul` (`YuQ9/Bridge/Defs.lean:118`), obtained from `QStab.Fourier.Basic.E_smul` (`QStab/Fourier/Basic.lean:72`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.smul :
    (∀ (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ),
      expect (fun x => c * f x) = c * expect f) := by
  sorry
