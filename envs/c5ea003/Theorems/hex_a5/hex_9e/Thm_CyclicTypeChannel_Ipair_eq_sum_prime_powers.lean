-- Prove2me | Theorems.hex_a5.hex_9e.Thm_CyclicTypeChannel_Ipair_eq_sum_prime_powers
-- name    : CyclicTypeChannel.Ipair_eq_sum_prime_powers
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:27:45.452928+00:00
-- url     : https://prove2.me/theorems/a59eb7a4-70b6-421d-b250-75b8f186f55f
-- title:
--   The type-pair channel is a sum over the primary components.
-- statement:
--   **The type-pair channel is a sum over the primary components.**  Iterating
--   CRT additivity, the information carried by a cyclic order is the sum of the
--   informations of its prime-power parts, so the whole growth table is determined
--   by the prime-power values alone.
--
--   ```lean
--   theorem CyclicTypeChannel.Ipair_eq_sum_prime_powers{n : ℕ} (hn : n ≠ 0) :
--       Ipair n = ∑ p ∈ n.primeFactors, Ipair (p ^ n.factorization p) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/CyclicTypeChannelCRTLaw.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/CyclicTypeChannelCRTLaw.lean#L214

-- Thm stub generated from Shared/CyclicTypeChannelCRTLaw.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_38.hex_c0.Def_Shared_CyclicTypeChannelCRTLaw
import Definitions.hex_1c.hex_33.Def_Shared_CyclicTypeChannelSymmetry
/-
# The CRT additivity law for the splitting-type channel

The exact evaluations show an arithmetic law behind the numbers: for coprime
cyclic orders the type-pair channel is *additive*,

  `I_pair (m * n) = I_pair m + I_pair n`.

This file proves the law in general (for the ordered type pair) from three
ingredients:

* the Chinese Remainder Theorem, which relabels the sample set `box (m*n)` as
  the product `box m ×ˢ box n`;
* the multiplicativity of the splitting type,
  `ord_{mn}(a) = ord_m(a) · ord_n(a)`, together with the fact that this
  factorisation is an *injective recoding* of the pair of component types;
* the additivity of the counting channel over independent products
  (`mutInfo_prod`).

The consequence is a structural explanation of the growth table:
the information of a cyclic order is a sum of primary contributions, so the
one-bit binary cap can be exceeded simply by multiplying orders together.
-/

open CyclicTypeChannel

open Finset

/-! ## 1. The ordered type-pair channel -/




/-! ## 2. Multiplicativity of the splitting type -/



/-! ## 3. The CRT relabelling of the sample set -/





/-! ## 4. The additivity law -/


/-! ## 5. From the ordered to the unordered pair -/




/-! ## 6. The channel is determined by its prime-power values -/

theorem CyclicTypeChannel.Ipair_eq_sum_prime_powers{n : ℕ} (hn : n ≠ 0) :
    Ipair n = ∑ p ∈ n.primeFactors, Ipair (p ^ n.factorization p) := by sorry
