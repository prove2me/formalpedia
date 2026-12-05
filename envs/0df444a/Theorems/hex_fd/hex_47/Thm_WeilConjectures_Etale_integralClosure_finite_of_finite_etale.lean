-- Prove2me | Theorems.hex_fd.hex_47.Thm_WeilConjectures_Etale_integralClosure_finite_of_finite_etale
-- name    : WeilConjectures.Etale.integralClosure_finite_of_finite_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:17.391672+00:00
-- url     : https://prove2.me/theorems/fd472c1c-f64c-596c-bd68-b169c75240a1
-- title:
--   Finiteness of the integral closure in a finite étale generic algebra
-- statement:
--   Let $A\subseteq B$ be domains with $B$ noetherian and integrally closed, $B_F$ the localization of $B$ at the nonzero elements of $A$, and $Y$ finite étale over $B_F$. Then the integral closure of $B$ in $Y$ is finite over $B$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 161.8 (tag 032L), p. 442. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors

theorem WeilConjectures.Etale.integralClosure_finite_of_finite_etale (A B BF Y : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [FaithfulSMul A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing Y] [Algebra B Y] [Algebra BF Y] [IsScalarTower B BF Y] [Module.Finite BF Y]
    [Algebra.Etale BF Y] :
    Module.Finite B (integralClosure B Y) := by sorry
