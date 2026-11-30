-- Prove2me | Theorems.hex_5f.hex_87.Thm_MoonshineJ_deltaPart_stable
-- name    : MoonshineJ.deltaPart_stable
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:46:32.671115+00:00
-- url     : https://prove2.me/theorems/5f87d29a-197b-4a32-b943-995eecef8406
-- title:
--   Any two sufficiently long truncations of the eta product agree.
-- statement:
--   Any two sufficiently long truncations of the eta product agree.
--
--   ```lean
--   theorem MoonshineJ.deltaPart_stable{N m m' : ℕ} (h : N ≤ m + 1) (h' : N ≤ m' + 1) :
--       AgreeBelow N (deltaPart m) (deltaPart m') := by sorry
--
--   /-! ## 6. The verified expansion -/
--
--
--
--
--
--   /-! ## 7. The head-table entry for the identity class -/
--
--
--
--
--
--
--   /-! ## 8. McKay's observation, on verified numbers
--
--   The dimensions of the smallest irreducible representations of the Monster are
--   `1`, `196883`, `21296876`, `842609326`, `19360062527`, `293553734298`.  The
--   following identities exhibit the verified `j`-coefficients as non-negative
--   integral combinations of them — the numerical shadow of the graded Monster
--   module `V♮`. -/
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/MoonshineJExpansion.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/MoonshineJExpansion.lean#L253

-- Thm stub generated from Shared/MoonshineJExpansion.lean
import Mathlib
import Definitions.hex_54.hex_a6.Def_Shared_MoonshineJExpansion

/-!
# A machine-verified `q`-expansion of the modular invariant `j`

The Monstrous-Moonshine head-character table records, for each of the `194`
conjugacy classes `g` of the Monster, the coefficient `c_g(1)` of `q` in the
McKay–Thompson series `T_g = q⁻¹ + 0 + c_g(1) q + ⋯`.  The entry for the
identity class `1A` is the coefficient of `q` in `j - 744`, i.e. the famous
`196884 = 196883 + 1` of McKay's observation.

This file *computes that entry from first principles inside Lean*, rather than
importing it as unverified data.  The route is purely formal-power-series
arithmetic over `ℤ`:

* `MoonshineJ.E4` is the Eisenstein series `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`, defined by
  its divisor-sum coefficients;
* `MoonshineJ.deltaPart m = ∏_{k=1}^{m} (1 - q^k)^24` is the truncated
  eta-product, so that `Δ = q · deltaPart ∞`;
* `MoonshineJ.deltaPart_stable` proves that the coefficients of `deltaPart m`
  below degree `N` do **not** depend on `m` once `m ≥ N - 1`, which is what makes
  "the" eta product well defined without any convergence theory;
* `MoonshineJ.E4_cube_agree_delta_mul_j` proves
  `E₄³ ≡ deltaPart 7 · J  (mod q⁸)` with
  `J = 1 + 744 q + 196884 q² + 21493760 q³ + 864299970 q⁴ + ⋯`,
  which is exactly the statement `j = q⁻¹ + 744 + 196884 q + ⋯` since
  `j = E₄³/Δ` and `Δ = q · deltaPart`;
* `MoonshineJ.j_coefficients_unique` shows the tabulated coefficients are
  *forced*: any power series `f` with `E₄³ ≡ deltaPart m · f (mod q⁸)` has the
  same first eight coefficients, because `deltaPart m` is a unit of `ℤ⟦X⟧`;
* `MoonshineJ.j_head_coefficient` is the resulting head-table entry
  `c_{1A}(1) = 196884`, and `MoonshineJ.mckay_head_1A` is McKay's
  `196884 = 196883 + 1`.

As a by-product the same computation verifies the first eight values of the
Ramanujan tau function (`MoonshineJ.tau_values`).

## Method

Formal power series are not computable, so the arithmetic is done on *lists of
integers* (truncated series) with an explicit convolution product, and a small
congruence calculus `MoonshineJ.AgreeBelow N` (`≡ mod Xᴺ`) transfers the
list-level identity — discharged by the kernel with `decide` — to genuine
`PowerSeries ℤ` statements.  `MoonshineJ.agreeBelow_iff_dvd` identifies
`AgreeBelow N` with divisibility by `Xᴺ`, which makes the congruence calculus
(products, powers, cancellation by units) pure ideal theory.
-/

open MoonshineJ

open Finset PowerSeries

/-! ## 1. Truncated integer series, represented by lists -/














/-! ## 2. The congruence calculus `≡ mod Xᴺ` -/









/-! ## 3. The list arithmetic computes power-series arithmetic -/






/-! ## 4. The eta product and the Eisenstein series -/







/-! ## 5. Truncation stability: the eta product is well defined -/

theorem MoonshineJ.deltaPart_stable{N m m' : ℕ} (h : N ≤ m + 1) (h' : N ≤ m' + 1) :
    AgreeBelow N (deltaPart m) (deltaPart m') := by sorry
