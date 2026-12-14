-- Prove2me | Theorems.hex_dc.hex_65.Thm_AutLimits_lemma_8
-- name    : AutLimits.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:39.091686+00:00
-- url     : https://prove2.me/theorems/dc6584d6-2f53-5e84-bb3a-3993b800eac8
-- title:
--   Lemma 8 (p. 50) — Order-17 elements in Sp(k, F2) and O(k, F2) groups
-- statement:
--   **Lemma 8** (arXiv:2609.19250v1, p. 50). Over F2, Φ17(x) = f1(x)f2(x) with f1 = x^8 + x^5 + x^4 + x^3 + 1 and f2 = x^8 + x^7 + x^6 + x^4 + x^2 + x + 1, both self-reciprocal irreducible of order 17; (1) for every even k ≥ 8, Sp(k,F2) has an element with characteristic polynomial f1(x)(x+1)^{k−8}; (2) for every k ≥ 9, O(k,F2) has an element with characteristic polynomial f1(x)(x+1)^{k−8}.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: Sp(k,F₂), O(k,F₂) on F₂^k → SpGL k, OGL k (Definition 37); reason: same groups
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 8, p. 50

import Mathlib
import Definitions.hex_e1.hex_52.Def_AutLimits_FlaggedIsometry
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials

set_option autoImplicit false

open Matrix Pointwise Polynomial

namespace AutLimits

/-- **Lemma 8** (order-17 elements in `Sp(k, F₂)` and `O(k, F₂)`; arXiv:2609.19250v1, p. 50).
Over `F₂`, `Φ₁₇ = f₁ f₂` with `f₁ = x⁸ + x⁵ + x⁴ + x³ + 1` and
`f₂ = x⁸ + x⁷ + x⁶ + x⁴ + x² + x + 1`, both self-reciprocal irreducible of order 17. Moreover:
1. for every even `k ≥ 8`, `Sp(k, F₂)` contains an element with characteristic polynomial
   `f₁(x)(x + 1)^{k-8}`;
2. for every `k ≥ 9`, `O(k, F₂)` contains an element with characteristic polynomial
   `f₁(x)(x + 1)^{k-8}`. -/
theorem lemma_8 :
    cyclotomic 17 (ZMod 2) = (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) *
      (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) ∧
    Irreducible (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
    IsSelfReciprocal (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) ∧
    IsSelfReciprocal (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) ∧
    polyOrder (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) = 17 ∧
    polyOrder (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) = 17 ∧
    (∀ k : ℕ, Even k → 8 ≤ k → ∃ g ∈ SpGL k,
      (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
        (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8)) ∧
    (∀ k : ℕ, 9 ≤ k → ∃ g ∈ OGL k,
      (g : Matrix (Fin k) (Fin k) (ZMod 2)).charpoly =
        (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * (X + 1) ^ (k - 8)) := by sorry

end AutLimits
