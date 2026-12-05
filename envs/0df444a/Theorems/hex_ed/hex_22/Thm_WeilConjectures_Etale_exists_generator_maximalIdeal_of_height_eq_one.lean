-- Prove2me | Theorems.hex_ed.hex_22.Thm_WeilConjectures_Etale_exists_generator_maximalIdeal_of_height_eq_one
-- name    : WeilConjectures.Etale.exists_generator_maximalIdeal_of_height_eq_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:13.833386+00:00
-- url     : https://prove2.me/theorems/ed22f9cd-8564-5e73-9bc3-0ad1dae3a8d0
-- title:
--   Localization of a normal noetherian domain at a height one prime has principal maximal ideal
-- statement:
--   Let $A$ be a noetherian integrally closed domain and $\mathfrak p$ a prime of height $1$. The maximal ideal of $A_{\mathfrak p}$ is principal.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 119.7 (tag 00PD), p. 285. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing

theorem WeilConjectures.Etale.exists_generator_maximalIdeal_of_height_eq_one {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    ∃ ϖ : Localization.AtPrime p, maximalIdeal (Localization.AtPrime p) = Ideal.span {ϖ} := by sorry
