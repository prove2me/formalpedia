-- Prove2me | Theorems.hex_df.hex_c8.Thm_SymQStab_Nine_monotoneRearrangementQ9
-- name    : SymQStab.Nine.monotoneRearrangementQ9
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T01:35:01.891288+00:00
-- url     : https://prove2.me/theorems/dfc89dd6-30d8-5789-9756-bfe6149d28e8
-- title:
--   Monotone rearrangement for $F_9(T_\rho g)$
-- statement:
--   For every dimension $N \ge 0$, every balanced Boolean function $g : \{-1,1\}^N \to \{-1,1\}$, and every correlation $0 < \rho < 1$, there exists a balanced monotone Boolean function $g' : \{-1,1\}^N \to \{-1,1\}$ such that
--
--   $$\mathbb{E}[F_9(T_\rho g)] \le \mathbb{E}[F_9(T_\rho g')].$$
-- source:
--   A. Javanmard, V. Mirrokni and D. P. Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Section 4.1 (Lemma 4.4) and Section 4.7

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.monotoneRearrangementQ9 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → 0 < ρ → ρ < 1 →
        ∃ g' : (Fin N → Bool) → ℝ,
          IsBalanced g' ∧ IsBoolean g' ∧ IsMonotone g' ∧
          expect (fun x => F9 (noiseOp ρ g x)) ≤ expect (fun x => F9 (noiseOp ρ g' x)) := by
  sorry
