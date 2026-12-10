-- Prove2me | Theorems.hex_e6.hex_9f.Thm_SymQStab_Nine_interval19BoundedEq
-- name    : SymQStab.Nine.interval19BoundedEq
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:26:22.989131+00:00
-- url     : https://prove2.me/theorems/e69f5980-4052-55df-bfb7-5d9e5f123bda
-- title:
--   Corollary 3.6: equality on q in (1, 9] holds only for dictators
-- statement:
--   ## The theorem (manuscript Corollary 3.6, equality cases)
--
--   Under the hypotheses of the symmetric $q$-stability inequality on $q \in [1,9]$, for every $q \in (1,9]$ and every interior correlation $0 < |\rho| < 1$, equality holds **if and only if** $g$ is a dictator or an anti-dictator.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.interval19BoundedEq :
    Q9Interval19BoundedEq := by
  sorry
