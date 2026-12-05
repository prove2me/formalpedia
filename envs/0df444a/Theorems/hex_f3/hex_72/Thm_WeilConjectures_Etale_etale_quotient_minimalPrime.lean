-- Prove2me | Theorems.hex_f3.hex_72.Thm_WeilConjectures_Etale_etale_quotient_minimalPrime
-- name    : WeilConjectures.Etale.etale_quotient_minimalPrime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:56.167519+00:00
-- url     : https://prove2.me/theorems/f37209b8-9dd8-57d4-b222-a989da2fdc69
-- title:
--   Quotients of a finite étale algebra by minimal primes are finite étale
-- statement:
--   Let $S$ be a noetherian integrally closed domain, $D$ finite étale over $S$ and $\mathfrak q$ a minimal prime of $D$. Then $D/\mathfrak q$ is finite étale over $S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.etale_quotient_minimalPrime (S D : Type) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsNoetherianRing S] [CommRing D] [Algebra S D] [Module.Finite S D]
    [Algebra.Etale S D] (q : Ideal D) (hq : q ∈ minimalPrimes D) :
    Algebra.Etale S (D ⧸ q) ∧ Module.Finite S (D ⧸ q) := by sorry
