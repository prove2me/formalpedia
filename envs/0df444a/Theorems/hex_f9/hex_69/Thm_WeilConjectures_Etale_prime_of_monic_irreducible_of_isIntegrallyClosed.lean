-- Prove2me | Theorems.hex_f9.hex_69.Thm_WeilConjectures_Etale_prime_of_monic_irreducible_of_isIntegrallyClosed
-- name    : WeilConjectures.Etale.prime_of_monic_irreducible_of_isIntegrallyClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:09.32633+00:00
-- url     : https://prove2.me/theorems/f96962b5-3a19-5594-8248-d5e62b31c9bb
-- title:
--   Monic irreducible polynomials over an integrally closed domain are prime
-- statement:
--   Over an integrally closed domain $D$, every monic irreducible $f\in D[X]$ is prime.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.prime_of_monic_irreducible_of_isIntegrallyClosed {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] {f : D[X]} (hm : f.Monic) (hirr : Irreducible f) : Prime f := by sorry
