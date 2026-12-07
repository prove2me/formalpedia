-- Prove2me | Theorems.hex_de.hex_8d.Thm_CityOT_ro_cr
-- name    : CityOT.ro_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:05.523262+00:00
-- url     : https://prove2.me/theorems/de8d260b-9423-5494-bf9d-09ca01570833
-- title:
--   A random oracle is correlation robust
-- statement:
--   Let $H:[m]\times\{0,1\}^k\to\{0,1\}^\ell$ be a uniformly random function, to which the adversary also has oracle access. For every adversary $A$ that makes at most $q$ oracle queries on every run (for all coins, inputs and oracles),
--   $$\left|\Pr[A^H(t,(H(j,t_j\oplus s))_j)=1]-\Pr[A^H(t,u)=1]\right|\le\frac{q}{2^k},$$
--   with $t,s,u$ uniform as in the correlation-robustness game.
-- source:
--   Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9, Fig. 1 and Theorem 1 (semi-honest) (correlation robustness, §2; random-oracle instantiation)

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **A random oracle is correlation robust.** Every oracle adversary making at most `q`
queries to a uniform random `H : Fin m → {0,1}^k → {0,1}^ℓ` has correlation-robustness
advantage at most `q / 2^k`. -/
theorem ro_cr {k m ℓ q : ℕ}
    (A : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bits ℓ)))
    (hA : A.Bounded q) :
    advCRro A ≤ (q : ℝ) / 2 ^ k := by sorry

end CityOT
