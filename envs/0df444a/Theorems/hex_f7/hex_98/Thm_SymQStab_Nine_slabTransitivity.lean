-- Prove2me | Theorems.hex_f7.hex_98.Thm_SymQStab_Nine_slabTransitivity
-- name    : SymQStab.Nine.slabTransitivity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:55:36.169325+00:00
-- url     : https://prove2.me/theorems/f7985f81-e788-5d6b-a097-7caa406e4d28
-- title:
--   The slab glue: strict q = 9 stability on [a,b] and [b,c] implies it on [a,c]
-- statement:
--   ## The slab glue of Section 4.11
--
--   If the strict symmetric $9$-stability inequality holds on the correlation slab $[a, b]$ and on the slab $[b, c]$, then it holds on the whole interval $[a, c]$.
--
--   This is the gluing principle that stitches the $37$ consecutive slabs of the interior partition of Section 4.11 into a single statement on $[3/20, 15/16]$. The reason it is immediate is that the strict inequality is a statement about each correlation separately: a correlation $\rho \in [a, c]$ either satisfies $\rho \le b$, in which case the inequality on $[a,b]$ applies, or it satisfies $\rho > b$, in which case $b \le \rho$ and the inequality on $[b,c]$ applies.
--
--   *Formalization Note.* This card is the glue hypothesis of the interior assembly card SymQStab.Nine.interiorAssembly.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.slabTransitivity :
    SlabTransitivity := by
  sorry
