-- Prove2me | solution 1 for Cryptography.TernaryReversible.kernel8a
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T05:03:14.06614+00:00
-- url     : https://prove2.me/submissions/f2f27b13-987c-476f-8bc9-7467d7ce9c25

-- Sol generated from Cryptography/TernaryReversible/Additive.lean
import Mathlib
import Definitions.hex_23.hex_e7.Def_Cryptography_TernaryReversible_Additive
import Definitions.hex_55.hex_81.Def_Cryptography_TernaryReversible_Core
import Theorems.hex_16.hex_eb.Thm_Cryptography_TernaryReversible_not_injective_of_kernel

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


/-- The same obstruction, phrased for all cycle lengths at once. -/
theorem not_cycleBijective_of_kernel {α β γ δ : Alph} {n : ℕ} (hn : 0 < n)
    (s : ZMod n → Alph) (hs : s ≠ (fun _ => 0))
    (hker : ∀ i : ZMod n, α * s (i - 1) + β * s i + γ * s (i + 1) = 0) :
    ¬ CycleBijective (addRule α β γ δ) :=
  fun hbij => not_injective_of_kernel s hs hker (hbij n hn).1

/-! ### The five kernel configurations

`𝔽₃` has roots of unity of orders `1, 2, 4, 8` in its algebraic closure (`𝔽₉ˣ` is cyclic
of order `8`), which is why cycles of these four lengths suffice. -/
















/-! ## The two directions -/








open Cryptography.TernaryReversible in
theorem solution{α β γ δ : Alph}
    (h : ∀ i : ZMod 8, α * kv8a (i - 1) + β * kv8a i + γ * kv8a (i + 1) = 0) :
    ¬ CycleBijective (addRule α β γ δ) :=
  not_cycleBijective_of_kernel (by norm_num) kv8a (by decide) h
