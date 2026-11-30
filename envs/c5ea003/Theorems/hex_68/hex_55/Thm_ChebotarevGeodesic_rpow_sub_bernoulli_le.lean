-- Prove2me | Theorems.hex_68.hex_55.Thm_ChebotarevGeodesic_rpow_sub_bernoulli_le
-- name    : ChebotarevGeodesic.rpow_sub_bernoulli_le
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:21:44.749152+00:00
-- url     : https://prove2.me/theorems/68550fbf-f99a-4c54-8c36-15e2a0d9bf01
-- title:
--   Reverse (decrement) Bernoulli inequality: for `p â¥ 1`, `0 < v` and `h â¤ v`,
-- statement:
--   **Reverse (decrement) Bernoulli inequality**: for `p â¥ 1`, `0 < v` and `h â¤ v`,
--   `(v - h)^p â¥ v^p - p v^{p-1} h`.  It bounds the jump `(n+1)^p - n^p` *from above*, which is
--   what controls the error term of `sparseCount`.
--
--   ```lean
--   theorem ChebotarevGeodesic.rpow_sub_bernoulli_le{v h p : ℝ} (hv : 0 < v) (hhv : h ≤ v) (hp : 1 ≤ p) :
--       v ^ p - p * v ^ (p - 1) * h ≤ (v - h) ^ p := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/ChebotarevGeodesicGaps.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/ChebotarevGeodesicGaps.lean#L203

-- Thm stub generated from Shared/ChebotarevGeodesicGaps.lean
import Mathlib
import Definitions.hex_c4.hex_7e.Def_Shared_ChebotarevGeodesic
import Definitions.hex_2e.hex_c0.Def_Shared_ChebotarevGeodesicGaps
import Definitions.hex_fb.hex_aa.Def_Shared_ChebotarevGeodesicTorus
/-
# Short-interval (additive window) gaps for Chebotarev geodesic counting functions

Motivated by *"Chebotarev geodesic theorem: non-split case"* and continuing the development in
`Shared.ChebotarevGeodesic`, `Shared.ChebotarevGeodesicEffective` and
`Shared.ChebotarevGeodesicTorus`.

`eventually_lt_of_window` (in `ChebotarevGeodesicEffective.lean`) proves the *multiplicative*
window statement: if `π x = c x^β + O(x^{θ+ε})` with `θ < β`, then every dilated window
`[x, λ x]`, `λ > 1`, eventually contains a new geodesic.  This file proves the much stronger
**additive** (short-interval) statement predicted by conjecture C4 of `FUTURE_DIRECTIONS.md`:

* `rpow_bernoulli_add_le` : the scaled Bernoulli inequality
  `x^β + β x^{β-1} h ≤ (x+h)^β` for `β ≥ 1`, `x > 0`, `h ≥ 0`;
* `eventually_lt_of_additive_window` : for every exponent `γ` with
  `1 - (β - θ) < γ ≤ 1` the interval `[x, x + x^{γ}]` eventually contains a point counted
  by `π`;
* `exists_additive_window_threshold` : the same statement in explicit `∃ X₀, ∀ x ≥ X₀` form;
* `chebotarev_gap_25_36` : the numerical instance of the paper — with main term `c·x` and
  exponent `25/36`, consecutive geodesics of a fixed conjugacy class are at distance
  `≪ x^{25/36 + ε}`;
* `torusCount_eq_of_mem_Ico`, `torusCount_no_short_gaps` : the *sharpness boundary*.  For the
  single non-split torus, whose main term is logarithmic rather than a positive power, the
  conclusion fails for **every** `γ < 1`: there are arbitrarily large `x` with no geodesic at
  all in `[x, x + x^{γ}]`.  So a power-size main term is not a technical convenience in
  `eventually_lt_of_additive_window`, it is exactly what makes short-interval gaps possible.
-/


open Finset Filter
open scoped Topology

open ChebotarevGeodesic

/-! ## A scaled Bernoulli inequality -/


/-! ## Geodesics in short intervals -/




/-! ## Sharpness: a logarithmic main term admits arbitrarily long gaps -/



/-! ## The critical window exponent is exactly `1 - (β - θ)`

The torus model above shows that *some* hypothesis on the size of the main term is needed.  We
now show that the numerical threshold `1 - (β - θ)` of `eventually_lt_of_additive_window` is
itself optimal, by exhibiting for every `θ ∈ [0,1)` a counting function with main term exactly
`x` and error exponent `θ` whose jumps are spaced `≍ x^{θ}` apart.  Writing `δ = 1 - θ`, the
example is the *`δ`-sparse counter*

  `sparseCount δ x = ⌊x^δ⌋^{1/δ}`,

which is constant on each interval `[n^{1/δ}, (n+1)^{1/δ})`. -/

theorem ChebotarevGeodesic.rpow_sub_bernoulli_le{v h p : ℝ} (hv : 0 < v) (hhv : h ≤ v) (hp : 1 ≤ p) :
    v ^ p - p * v ^ (p - 1) * h ≤ (v - h) ^ p := by sorry
