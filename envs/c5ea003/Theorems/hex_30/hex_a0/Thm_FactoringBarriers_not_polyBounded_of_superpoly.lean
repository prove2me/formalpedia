-- Prove2me | Theorems.hex_30.hex_a0.Thm_FactoringBarriers_not_polyBounded_of_superpoly
-- name    : FactoringBarriers.not_polyBounded_of_superpoly
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:50:26.387134+00:00
-- url     : https://prove2.me/theorems/30a0991e-f52b-4b79-81d5-3323eae6d051
-- title:
--   A superpolynomial function is not polynomially bounded.
-- statement:
--   A superpolynomial function is not polynomially bounded.
--
--   ```lean
--   theorem FactoringBarriers.not_polyBounded_of_superpoly{f : ℝ → ℝ} (hf : Superpoly f) :
--       ¬ PolyBounded f := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/FactoringBarriers/AsymptoticLadder.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/FactoringBarriers/AsymptoticLadder.lean#L182

-- Thm stub generated from Cryptography/FactoringBarriers/AsymptoticLadder.lean
import Mathlib
import Definitions.hex_28.hex_eb.Def_Cryptography_FactoringBarriers_AsymptoticLadder

/-!
# The Asymptotic Ladder for Classical Factoring Barriers

This file develops the *quantitative* backbone of the conditional-impossibility
framework for classical integer factoring.  Every known classical factoring
resource comes with a running-time barrier, and each barrier is expressed in
terms of the bit-size parameter `x = log N`.

The three shapes that occur are

* `x ↦ exp (b * x)` (exponential; e.g. `N^{1/4}` for Pollard rho, `b = 1/4`);
* `Lfun α c x = exp (c * x^α * (log x)^(1-α))` (subexponential `L_N[α, c]`;
  e.g. `L_N[1/3,c]` for the number field sieve, `L_p[1/2,√2]` for ECM);
* `x ↦ C * x^d` (polynomial — the target of a hypothetical fast algorithm).

Main results:

* `Superpoly_exp_rpow`  : `exp (c * x^α)` is superpolynomial for `c, α > 0`;
* `Lfun_superpoly`      : `L[α,c]` is superpolynomial for `0 < α ≤ 1`, `c > 0`;
* `Lfun_subexp`         : `L[α,c]` is *sub*exponential for `0 < α < 1`;
* `not_polyBounded_of_superpoly` : a superpolynomial lower bound rules out
  polynomially bounded running time.

Together these say that the `L`-functions occupy a genuine intermediate rung of
the ladder: strictly above every polynomial and strictly below every exponential.
-/

open FactoringBarriers

open Filter Real
open scoped Topology

/-! ## Growth classes -/





/-! ## Superpolynomiality is inherited by domination -/


/-! ## The basic exponential rung -/



/-! ## The `L`-functions are superpolynomial -/



/-! ## The `L`-functions are subexponential -/



/-! ## Superpolynomial lower bounds exclude polynomial time -/

theorem FactoringBarriers.not_polyBounded_of_superpoly{f : ℝ → ℝ} (hf : Superpoly f) :
    ¬ PolyBounded f := by sorry
