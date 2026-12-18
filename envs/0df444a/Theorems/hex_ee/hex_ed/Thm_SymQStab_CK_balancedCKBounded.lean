-- Prove2me | Theorems.hex_ee.hex_ed.Thm_SymQStab_CK_balancedCKBounded
-- name    : SymQStab.CK.balancedCKBounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T09:05:03.887418+00:00
-- url     : https://prove2.me/theorems/eeed590b-9c29-5a50-a1c6-3ef37f2d2f65
-- title:
--   The balanced Courtade–Kumar inequality
-- statement:
--   ## The balanced Courtade–Kumar inequality
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $|\rho| \le 1$,
--
--   $$h_2\left(\frac{1+|\rho|}{2}\right) \le \mathbb{E}\left[h_2\left(\frac{1+T_\rho f}{2}\right)\right].$$
--
--   Here $h_2$ is the binary entropy in natural logarithms, $h_2(p) = -(p \ln p + (1-p) \ln (1-p))$, and $T_\rho$ is the Bonami–Beckner noise operator. The dictators and anti-dictators minimise the averaged entropy: the value $h_2((1+|\rho|)/2)$ attained by a dictator is the lower bound. This is the balanced form of the Courtade–Kumar inequality, part (2) of Corollary 3.6 of Javanmard, Mirrokni and Woodruff, and it is the $q \to 1$ limit of the $q$-stability inequalities.
--
--   *Formalization Note.* This is proposition `BalancedCKBounded` (C0) of the trusted specification module `Definitions.Def_SymQStabSpec`. The inequality is scale-invariant in the logarithm base, so it holds for the base-2 entropy as well.
-- source:
--   Javanmard, Mirrokni and Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Corollary 3.6 part (2) (spec proposition BalancedCKBounded, C0)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.CK.balancedCKBounded : BalancedCKBounded := by
  sorry
