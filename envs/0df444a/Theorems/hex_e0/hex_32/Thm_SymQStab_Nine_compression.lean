-- Prove2me | Theorems.hex_e0.hex_32.Thm_SymQStab_Nine_compression
-- name    : SymQStab.Nine.compression
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:46:18.572155+00:00
-- url     : https://prove2.me/theorems/e032f9ac-b9bd-5593-8f86-2304e8fc15d7
-- title:
--   The coordinate monotone rearrangement for the q = 9 potential F9
-- statement:
--   ## The coordinate monotone rearrangement for the $q = 9$ potential
--
--   **Mechanism lemma.** Let $f : \{-1,1\}^n \to \{-1,1\}$ be balanced and Boolean, and let $0 \le \rho \le 1$. Then there is a balanced monotone Boolean $g$ on the same cube with
--
--   $$\mathbb{E}\!\left[F_9(T_\rho f)\right] \;\le\; \mathbb{E}\!\left[F_9(T_\rho g)\right],$$
--
--   and, if in addition $0 < \rho < 1$ and the two sides are equal, then $g$ is $f$ composed with a coordinate reflection $x \mapsto x \mathbin{\mathrm{xor}} m$, i.e. $g(x) = f(x \mathbin{\mathrm{xor}} m)$.
--
--   This is the monotone rearrangement of Section 4.1 specialised to the polynomial potential $F_9$, and it is the step that carries the $q = 9$ proof from monotone functions back to arbitrary Boolean ones. The direction of the inequality is the convex one: $F_9$ is strictly convex on $[-1,1]$, so the monotone rearrangement *maximises* the potential, and the conjecture needs the maximiser to be the dictator.
--
--   The upstream donor is `YuQ9.Reduction.SortHull.compression_F9` (`YuQ9/Reduction/SortHull.lean:354`), which obtains it from the general compression lemma `QStab.Compression.compression_general` (`QStab/Stage1/Compression.lean:605`) applied to the strictly concave potential $-F_9$.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.compression :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → 0 ≤ ρ → ρ ≤ 1 →
      ∃ g : (Fin N → Bool) → ℝ,
        IsBalanced g ∧ IsBoolean g ∧ IsMonotone g ∧
        expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) ∧
        (0 < ρ → ρ < 1 →
          expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) →
          ∃ m : Fin N → Bool, ∀ x, g x = f (fun y => Bool.xor (x y) (m y)))) := by
  sorry
