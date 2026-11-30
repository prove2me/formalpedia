-- Prove2me | Theorems.hex_dc.hex_2f.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_dvd_discr
-- name    : ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_dvd_discr
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:24.221062+00:00
-- url     : https://prove2.me/theorems/dc2f43bf-d110-578e-ba53-08f36061e91c
-- title:
--   Unique ideal of norm $p^k$ above a discriminant prime
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic and let $p$ be a rational prime dividing $\mathrm{disc}\,K$. Then $p$ ramifies in $\mathcal{O}_K$: there is a unique prime ideal $\mathfrak{p}$ above $p$, with ramification index $2$ and inertia degree $1$, so $N(\mathfrak{p})=p$. Consequently, for every $k\ge 0$,
--
--   $$
--   \#\{I\subseteq\mathcal{O}_K:N(I)=p^k\}=1,
--   $$
--
--   the unique such ideal being $\mathfrak{p}^k$.
--
--   **Formalization Note** Ramified counting leaf for `quadratic_ideal_count_at_prime_pow_of_chi_eq_zero`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8; Dedekind–Kummer for quadratic fields

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem quadratic_ideal_count_at_prime_pow_of_dvd_discr (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hdvd : (p : ℤ) ∣ discr K) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by sorry

end ClassNumberFormula
