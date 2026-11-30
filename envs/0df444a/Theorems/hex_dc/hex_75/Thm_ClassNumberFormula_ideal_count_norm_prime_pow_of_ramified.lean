-- Prove2me | Theorems.hex_dc.hex_75.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_ramified
-- name    : ClassNumberFormula.ideal_count_norm_prime_pow_of_ramified
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:00:51.450239+00:00
-- url     : https://prove2.me/theorems/dc75266c-63ab-56ac-93e5-c7490cd3ffd6
-- title:
--   Unique ideal of norm $p^k$ above a ramified prime
-- statement:
--   Let $K$ be a number field and $p$ a rational prime. Suppose there is a prime ideal $\mathfrak{p}\subset\mathcal{O}_K$ with $N(\mathfrak{p})=p$ and $(p)=\mathfrak{p}^2$. Then for every $k\ge 0$,
--
--   $$
--   \#\{I\subseteq\mathcal{O}_K:N(I)=p^k\}=1,
--   $$
--
--   the unique such ideal being $\mathfrak{p}^k$.
--
--   **Formalization Note** Local counting leaf for ramified primes; pairs with `dvd_discr_implies_ramified`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8; unique factorization of ideals

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem ideal_count_norm_prime_pow_of_ramified (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (𝔭 : Ideal (𝓞 K)) (hpI : 𝔭.IsPrime)
    (hnorm : Ideal.absNorm 𝔭 = p)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔭 ^ 2) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by sorry

end ClassNumberFormula
