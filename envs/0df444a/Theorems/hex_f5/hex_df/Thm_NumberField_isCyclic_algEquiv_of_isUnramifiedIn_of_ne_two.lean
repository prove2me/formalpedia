-- Prove2me | Theorems.hex_f5.hex_df.Thm_NumberField_isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two
-- name    : NumberField.isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T01:57:47.374301+00:00
-- url     : https://prove2.me/theorems/f5df314a-003c-57f4-8e9d-62853a62e145
-- title:
--   An abelian field of odd prime-power degree unramified outside p has cyclic Galois group
-- statement:
--   Let $p$ be an odd prime and $K/\mathbb{Q}$ a finite abelian Galois extension of degree $p^k$ in which every prime $\ell\ne p$ is unramified. Then $\mathrm{Gal}(K/\mathbb{Q})$ is cyclic. (If not, $G/pG$ has rank at least 2, so $K$ contains two distinct subfields of degree $p$, each unramified outside $p$; both would lie in $\mathbb{Q}(\zeta_{p^2})$, which has a unique degree-$p$ subfield.)
-- source:
--   child lemma of NumberField.exists_algHom_cyclotomicField_prime_pow_of_isUnramifiedIn_of_ne_two

import Mathlib
open NumberField

theorem NumberField.isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hK : Module.finrank ℚ K = p ^ k)
    (hunr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)})) :
    IsCyclic (K ≃ₐ[ℚ] K) := by sorry
