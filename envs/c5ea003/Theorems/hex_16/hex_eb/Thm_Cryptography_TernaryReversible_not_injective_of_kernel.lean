-- Prove2me | Theorems.hex_16.hex_eb.Thm_Cryptography_TernaryReversible_not_injective_of_kernel
-- name    : Cryptography.TernaryReversible.not_injective_of_kernel
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:45:03.800866+00:00
-- url     : https://prove2.me/theorems/16eb9e3d-b197-4eff-9743-506683d6d5c9
-- title:
--   A nonzero configuration killed by the linear part of an affine rule witnesses the
-- statement:
--   A nonzero configuration killed by the linear part of an affine rule witnesses the
--   failure of injectivity on that cycle.
--
--   ```lean
--   theorem Cryptography.TernaryReversible.not_injective_of_kernel{α β γ δ : Alph} {n : ℕ}
--       (s : ZMod n → Alph) (hs : s ≠ (fun _ => 0))
--       (hker : ∀ i : ZMod n, α * s (i - 1) + β * s i + γ * s (i + 1) = 0) :
--       ¬ Function.Injective (globalMap (n := n) (addRule α β γ δ)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/TernaryReversible/Additive.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/TernaryReversible/Additive.lean#L45

-- Thm stub generated from Cryptography/TernaryReversible/Additive.lean
import Mathlib
import Definitions.hex_23.hex_e7.Def_Cryptography_TernaryReversible_Additive
import Definitions.hex_55.hex_81.Def_Cryptography_TernaryReversible_Core

/-!
# The classification claim is *true* inside the affine class

The refutation files show that the single-coordinate classification claim fails for
general ternary radius-one rules.  This file proves the complementary positive result:
restricted to **affine rules over `𝔽₃`**

`addRule α β γ δ a b c = α * a + β * b + γ * c + δ`,

the claim is exactly right — such a rule is bijective on every nonempty finite cycle
**iff** exactly one of the three coefficients is nonzero, i.e. iff the rule is a single
coordinate followed by the permutation `x ↦ α x + δ`.

Conceptually the global map on the `n`-cycle is multiplication by the Laurent
polynomial `α x⁻¹ + β + γ x` in `𝔽₃[x]/(xⁿ - 1)`, so bijectivity for all `n` forces the
polynomial `α + β x + γ x²` to have no root among the roots of unity, i.e. no nonzero
root at all — which for a polynomial of degree `≤ 2` means it is a monomial.  The proof
below is the effective form of this statement: for each of the twenty-one bad
coefficient triples we exhibit an explicit nonzero kernel configuration on a cycle of
length `1`, `2`, `4` or `8` (these are exactly the orders of the roots of unity that can
occur over `𝔽₃`), and the six good triples are handled by the single-coordinate theorem.

## Main results

* `addRule_cycleBijective_iff` — the classification for affine rules;
* `not_cycleBijective_of_kernel` — the general kernel obstruction.
-/

open Cryptography
open TernaryReversible




/-! ## The kernel obstruction -/

theorem Cryptography.TernaryReversible.not_injective_of_kernel{α β γ δ : Alph} {n : ℕ}
    (s : ZMod n → Alph) (hs : s ≠ (fun _ => 0))
    (hker : ∀ i : ZMod n, α * s (i - 1) + β * s i + γ * s (i + 1) = 0) :
    ¬ Function.Injective (globalMap (n := n) (addRule α β γ δ)) := by sorry
