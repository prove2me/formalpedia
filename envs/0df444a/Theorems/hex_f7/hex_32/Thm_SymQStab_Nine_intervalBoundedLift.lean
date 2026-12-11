-- Prove2me | Theorems.hex_f7.hex_32.Thm_SymQStab_Nine_intervalBoundedLift
-- name    : SymQStab.Nine.intervalBoundedLift
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:27:04.203777+00:00
-- url     : https://prove2.me/theorems/f73283d5-d7f9-5491-a411-b5e2c27ee165
-- title:
--   The convex-hull lift of the symmetric q-stability inequality to bounded functions, for every q >= 1
-- statement:
--   ## The convex-hull lift of the interval inequality, for bounded inputs
--
--   **Mechanism lemma.** Fix an exponent $q \ge 1$ and assume $S_q$ is convex on $[-1,1]$. If the symmetric $q$-stability inequality holds for every balanced Boolean function at correlation $\rho$, then it holds for every balanced bounded function at the same correlation.
--
--   This is the bounded version of the convex-hull lifting step, applied to the whole family $S_q$ rather than to $F_9$ alone. The upstream donor is `YuQ9.Reduction.SortHull.hull_convex_ineq` (with `hull_convex_strict` for the strictness variant).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalBoundedLift :
    ∀ (q : ℝ), 1 ≤ q → ConvexOn ℝ (Set.Icc (-1) 1) (Sq q) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) := by
  sorry
