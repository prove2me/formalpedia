-- Prove2me | Theorems.hex_8f.hex_4f.Thm_Shared_UnimodalArgmaxBracketing_binomialWeight_lt_succ_iff
-- name    : Shared.UnimodalArgmaxBracketing.binomialWeight_lt_succ_iff
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:51:07.715184+00:00
-- url     : https://prove2.me/theorems/8f4f881a-b5a7-447a-981b-9cbad69f2bd2
-- title:
--   The basic rise criterion: the weights rise strictly at `k` iff `k + 1 < Î¸`.
-- statement:
--   The basic rise criterion: the weights rise strictly at `k` iff `k + 1 < Î¸`.
--
--   ```lean
--   theorem Shared.UnimodalArgmaxBracketing.binomialWeight_lt_succ_iff(hp : 0 < p) (hq : 0 < q) {k : ℕ} (hk : k < n) :
--       binomialWeight n p q k < binomialWeight n p q (k + 1) ↔
--         ((k : ℝ) + 1) < modeParameter n p q := by sorry
--
--   /-! ## The two bracketing degrees, explicitly -/
--
--
--
--
--   /-! ## The explicit comparison of the two bracketing degrees -/
--
--
--
--   /-! ## Dependence of the brackets on the parameters -/
--
--
--
--
--
--
--
--   /-! ## Arithmetic form of the comparison, and the classical case `p = q = 1` -/
--
--
--
--
--
--
--
--
--   /-! ## The largest term of the binomial expansion -/
--
--
--   /-! ## Every degree is a Newton-polygon vertex
--
--   Strict log-concavity says that the points `(k, log C(n,k))` are in *strictly convex
--   position*.  Equivalently: after tilting by a suitable weight `p^k` every single
--   degree `d ≤ n` becomes the **unique** maximiser.  This is the sweep of the argmax as
--   the threshold `θ` runs through `(0, n+1)`. -/
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/UnimodalArgmaxBinomial.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/UnimodalArgmaxBinomial.lean#L137

-- Thm stub generated from Shared/UnimodalArgmaxBinomial.lean
import Mathlib
import Definitions.hex_26.hex_1a.Def_Shared_UnimodalArgmaxBinomial
import Definitions.hex_32.hex_6c.Def_Shared_UnimodalArgmaxBracketing
/-
# The two bracketing degrees of the binomial weights, explicitly

Companion to `Shared.UnimodalArgmaxBracketing`.  There the abstract theory was set
up: a strictly log-concave positive window `a 0, …, a n` is strictly unimodal and
its maximiser set is the interval `[firstArgmax, lastArgmax]` between the two
bracketing degrees, whose gap is `0` or `1`.

Here the abstract machine is run on the **binomial weights**

`binomialWeight n p q k = C(n,k) * p ^ k * q ^ (n - k)`  (`p, q > 0`),

the individual terms of the binomial theorem for `(p + q) ^ n`.  The output is a
completely explicit description of both bracketing degrees in terms of the single
real *mode parameter*

`modeParameter n p q = (n + 1) * p / (p + q)`.

Main results:

* `Nat.choose_mul_choose_lt_choose_sq` — strict log-concavity of a row of Pascal's
  triangle (`C(n,k) * C(n,k+2) < C(n,k+1)^2`), proved from
  `Nat.choose_succ_right_eq` alone.
* `binomialWeight_strictLogConcaveOn` — the weights form a strictly log-concave
  window.
* `binomialWeight_firstArgmax` : `d⁻ = ⌈θ⌉₊ - 1`,
  `binomialWeight_lastArgmax` : `d⁺ = ⌊θ⌋₊`.
* `binomialWeight_bracket_gap` : `d⁺ = d⁻ + 1 ↔ θ ∈ ℕ` — **the explicit comparison
  of the two bracketing degrees**.
* `binomialWeight_nat_bracket_gap` : for natural weights, the plateau occurs iff
  `(p + q) ∣ (n + 1) * p`.
* `choose_firstArgmax`, `choose_lastArgmax`, `choose_bracket_gap` : for `p = q = 1`
  the degrees are `n / 2` and `(n + 1) / 2`, and the plateau occurs iff `n` is odd.
* `binomialWeight_max_term_bracket` : the largest term of the binomial expansion is
  squeezed between `(p+q)^n / (n+1)` and `(p+q)^n`.
-/

open Shared
open UnimodalArgmaxBracketing

/-! ## Strict log-concavity of a row of Pascal's triangle -/


/-! ## The binomial weights -/



variable {n : ℕ} {p q : ℝ}





/-! ## The rise criterion -/

theorem Shared.UnimodalArgmaxBracketing.binomialWeight_lt_succ_iff(hp : 0 < p) (hq : 0 < q) {k : ℕ} (hk : k < n) :
    binomialWeight n p q k < binomialWeight n p q (k + 1) ↔
      ((k : ℝ) + 1) < modeParameter n p q := by sorry
