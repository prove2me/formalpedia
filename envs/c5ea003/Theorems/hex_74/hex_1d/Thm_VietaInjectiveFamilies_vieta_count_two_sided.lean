-- Prove2me | Theorems.hex_74.hex_1d.Thm_VietaInjectiveFamilies_vieta_count_two_sided
-- name    : VietaInjectiveFamilies.vieta_count_two_sided
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T22:53:06.759464+00:00
-- url     : https://prove2.me/theorems/741dc401-afbd-40e0-ac9c-9b01bfc35573
-- title:
--   Two-sided square-root bound.
-- statement:
--   **Two-sided square-root bound.**  Counting both signs, the Vieta identity
--   produces at least `2⌊√(N/6)⌋` nonzero integers of absolute value `≤ N`.
--
--   ```lean
--   theorem VietaInjectiveFamilies.vieta_count_two_sided(N m : ℕ) (h : 3 * m * (m + 1) ≤ N) :
--       2 * m ≤ (absRepSet N).ncard := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `NumberTheory/VietaInjectiveFamilies.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/NumberTheory/VietaInjectiveFamilies.lean#L262

-- Thm stub generated from NumberTheory/VietaInjectiveFamilies.lean
import Mathlib
import Definitions.hex_d3.hex_88.Def_NumberTheory_VietaInjectiveFamilies

/-!
# Injective subfamilies of the Vieta three-cube identity

The Vieta identity `a³ + b³ + (-a-b)³ = -3ab(a+b)` produces, for every pair of
integers `(a, b)`, an integer which is a sum of three cubes.  This file studies
the *value map* `vietaValue a b = -3ab(a+b)` of that identity from the point of
view of injectivity and of quantitative counting:

* the exact six-element symmetry group of the value map (`vietaValue_symm_*`),
  which is the structural reason why the map is never injective on all of `ℤ²`;
* a residual collision *inside* the fundamental domain `1 ≤ a ≤ b`
  (`vieta_not_injOn_fundamental_domain`), showing that no ordering restriction
  alone can produce injectivity;
* a divisor bound for the multiplicity of a value
  (`vieta_multiplicity_le_card_divisors`), which is the arithmetic mechanism
  behind those collisions;
* two genuinely injective subfamilies:
  the *spine* `a = 1` (`spineNat_strictMono`) and the two-parameter
  *dyadic family* `a = 2^i`, `b` odd (`dyadNat_inj`), whose injectivity is
  proved via the `2`-adic valuation;
* quantitative lower bounds for the number of positive integers `≤ N` produced
  by the identity, all of them with **three nonzero cubes** (no padded `0³`):
  `vieta_count_ge_sqrt` gives `⌊√(N/6)⌋` and `vieta_count_dyadic` gives a
  two-parameter count `I * m`.

Everything is elementary but the counting statements are honest cardinality
statements about `Set.ncard` of the represented sets.
-/

open VietaInjectiveFamilies

/-! ## Basic definitions -/







/-! ## The symmetry group: why global injectivity is impossible -/









/-! ## Multiplicity of a Vieta value is bounded by its divisor count -/



/-! ## The represented set and its cardinality -/






/-! ## The spine `a = 1` -/







/-! ## Both signs at once -/

theorem VietaInjectiveFamilies.vieta_count_two_sided(N m : ℕ) (h : 3 * m * (m + 1) ≤ N) :
    2 * m ≤ (absRepSet N).ncard := by sorry
