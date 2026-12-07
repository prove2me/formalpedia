-- Prove2me | Theorems.hex_e3.hex_cd.Thm_CityLMW_bv_secure
-- name    : CityLMW.bv_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.828027+00:00
-- url     : https://prove2.me/theorems/e3cd7570-6ffe-5aae-8d36-2a1cd8670625
-- title:
--   Theorem 3.2 — BV security from Ring LWE
-- statement:
--   For $n\ge1$, every $k$-message IND-CPA adversary $A$ against the BV scheme satisfies $\mathrm{Adv}^{\mathrm{cpa},k}_{\mathsf{bv}}(A)\le\mathrm{Adv}^{\mathrm{rlwe}}(\mathsf{bvRed}(A,0))+\mathrm{Adv}^{\mathrm{rlwe}}(\mathsf{bvRed}(A,1))$ for $k$-sample scaled-error Ring LWE.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Theorem 3.2 (Security), p. 17

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Theorem 3.2, security.** For `n ≥ 1`, every `k`-message IND-CPA adversary `A` against
`bv n q d D χ` has advantage at most the sum of the `k`-sample scaled-error RingLWE advantages
of the fixed reductions `bvRed A false` and `bvRed A true`. -/
theorem bv_secure (n q d D k : ℕ) [NeZero q] {Ωχ : Type} [Fintype Ωχ] [Nonempty Ωχ]
    (χ : Ωχ → Q n q) (hn : 0 < n) (A : CPAAdv d (RR n q D) k) :
    advCPA (bv n q d D χ) k A ≤
      advRLWE n q d χ k (bvRed n q d D k A false) +
        advRLWE n q d χ k (bvRed n q d D k A true) := by sorry

end CityLMW
