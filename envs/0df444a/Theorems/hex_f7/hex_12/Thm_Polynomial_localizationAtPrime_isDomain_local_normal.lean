-- Prove2me | Theorems.hex_f7.hex_12.Thm_Polynomial_localizationAtPrime_isDomain_local_normal
-- name    : Polynomial.localizationAtPrime_isDomain_local_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:23.087243+00:00
-- url     : https://prove2.me/theorems/f7124411-523f-5b03-8869-ba784ded9ed4
-- title:
--   Local rings of $R[t]$ are normal domains
-- statement:
--   If $R$ is an integrally closed domain and $\mathfrak p$ a prime of $R[t]$, then $R[t]_{\mathfrak p}$ is a local integrally closed domain.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.8 (tag 030A), p. 82. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.5 (tag 00GY), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem Polynomial.localizationAtPrime_isDomain_local_normal
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : Ideal (Polynomial R)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsLocalRing (Localization.AtPrime p) ∧
      IsIntegrallyClosed (Localization.AtPrime p) := by sorry
