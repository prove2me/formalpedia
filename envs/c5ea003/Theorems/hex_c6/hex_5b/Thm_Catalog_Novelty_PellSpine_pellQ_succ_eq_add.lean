-- Prove2me | Theorems.hex_c6.hex_5b.Thm_Catalog_Novelty_PellSpine_pellQ_succ_eq_add
-- name    : Catalog.Novelty.PellSpine.pellQ_succ_eq_add
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:14:20.301986+00:00
-- url     : https://prove2.me/theorems/c65b645f-3ad4-4fa8-acfc-e62525c4f9f6
-- title:
--   `Q (n+1) = P (n+1) + P n`: the companion sequence is the "trace" of the spine.
-- statement:
--   `Q (n+1) = P (n+1) + P n`: the companion sequence is the "trace" of the spine.
--
--   ```lean
--   theorem Catalog.Novelty.PellSpine.pellQ_succ_eq_add(n : ℕ) : pellQ (n + 1) = pellP (n + 1) + pellP n := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/PellSpineCore.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/PellSpineCore.lean#L73

-- Thm stub generated from Novelty/PellSpineCore.lean
import Mathlib
import Definitions.hex_6d.hex_94.Def_Novelty_PellSpineCore
/-
# The Pell spine: core arithmetic of the silver-ratio recursion

The *silver ratio* `1 + √2` is the fundamental unit of `ℤ[√2]`, and it already appears
throughout the catalog (`Novelty.BerggrenTreeCriticalLine.silverUnit`,
`Novelty.HyperbolicBerggrenSilverGrowth.silver`, `Shared.BerggrenTQC.SilverSpectrum`).
Its integral shadow is the pair of sequences

* `pellP` : `0, 1, 2, 5, 12, 29, 70, 169, 408, …`  (Pell numbers, OEIS A000129)
* `pellQ` : `1, 1, 3, 7, 17, 41, 99, 239, 577, …`  (half-companion Pell, OEIS A001333)

determined by `(1 + √2)ⁿ = pellQ n + pellP n · √2`.

This file develops the *core* arithmetic of the pair — everything the downstream files
(`Novelty.PellSpineDivisibility`, `Novelty.PellSpinePythagorean`) need:

* `pellP_add`, `pellQ_add` — the two addition laws, proved by a single simultaneous
  two-step induction;
* `pell_equation` — `Q n ^ 2 - 2 * P n ^ 2 = (-1)^n` over `ℤ`, the unit-norm identity;
* `pellP_coprime_pellQ` — its immediate corollary, the key coprimality input for the
  strong-divisibility theory;
* `pellMat_pow` — the *algebraic bridge*: `!![2,1;1,0] ^ (n+1) = !![P (n+2), P (n+1); P (n+1), P n]`,
  from which `pell_cassini` drops out of multiplicativity of the determinant;
* growth and monotonicity facts.

No result here is definitional: each identity needs either an induction or the
determinant bridge.
-/

open Catalog.Novelty.PellSpine

/-! ## Definitions -/





/-! ## The mutual one-step laws -/

theorem Catalog.Novelty.PellSpine.pellQ_succ_eq_add(n : ℕ) : pellQ (n + 1) = pellP (n + 1) + pellP n := by sorry
