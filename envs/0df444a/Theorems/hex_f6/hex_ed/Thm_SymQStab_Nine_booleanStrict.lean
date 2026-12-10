-- Prove2me | Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
-- name    : SymQStab.Nine.booleanStrict
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:54.821107+00:00
-- url     : https://prove2.me/theorems/f6ed7ab6-dc25-5f56-9b36-5287fb779ab1
-- title:
--   Strict q = 9 inequality for balanced Boolean non-dictators
-- statement:
--   ## The strict $q = 9$ inequality for Boolean functions (Section 4.7)
--
--   For every $n \ge 0$, every balanced Boolean non-dictator $f : \{-1,1\}^n \to \{-1,1\}$ and every $0 < \rho < 1$,
--
--   $\mathbb{E}\!\left[F_9(T_\rho f)\right] < F_9(\rho).$
--
--   This is the Boolean consequence of the monotone reduction target: the monotone rearrangement of Section 4.1 replaces $f$ by a monotone function with the same mean and no smaller stability functional, and the strict inequality transfers back.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.booleanStrict :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  sorry
