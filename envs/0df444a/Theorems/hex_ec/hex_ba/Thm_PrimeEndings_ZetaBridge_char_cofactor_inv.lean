-- Prove2me | Theorems.hex_ec.hex_ba.Thm_PrimeEndings_ZetaBridge_char_cofactor_inv
-- name    : PrimeEndings.ZetaBridge.char_cofactor_inv
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:27:43.056865+00:00
-- url     : https://prove2.me/theorems/ecba7b74-0c60-5417-884c-094d17d7860c
-- title:
--   Multiplying by p cubed undoes p for every character mod 10
-- statement:
--   Here $\chi$ is a Dirichlet character modulo $10$ with values in $\mathbb{C}$, evaluated at the residue of $n$ in $\mathbb{Z}/10\mathbb{Z}$.
--
--   For every $p$ with $\gcd(p,10)=1$,
--   $$
--   \chi(p^{3})\,\chi(p)=1 ,\qquad\text{so}\qquad \chi(p^{3})=\chi(p)^{-1}.
--   $$
--
--   This is the character form of the forced cofactor digit: if $n=pk$ then $k\equiv n\,p^{3}\pmod{10}$, because $p^{3}$ is the inverse of $p$ modulo $10$. It is the factor $\chi(a)^{-1}$ that appears when the primes of one ending are isolated through the four characters.
-- source:
--   Bridge between the accepted last-digit theorems PrimeEndings.Digits.* (pow_four_ending, primitive_roots_ten) and Dirichlet characters mod 10; classical: the unit group mod 10 is cyclic of order 4 (phi(10) = 4), see any text on Dirichlet characters, e.g. Apostol, Introduction to Analytic Number Theory, ch. 6

import Mathlib

namespace PrimeEndings.ZetaBridge
theorem char_cofactor_inv (χ : DirichletCharacter ℂ 10) {p : ℕ} (hp : Nat.Coprime p 10) :
    χ ((p ^ 3 : ℕ) : ZMod 10) * χ (p : ZMod 10) = 1 := by sorry
end PrimeEndings.ZetaBridge
