-- Prove2me | Theorems.hex_e7.hex_48.Thm_Algebra_integral_extension_hasGoingDown
-- name    : Algebra.integral_extension_hasGoingDown
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:02.552173+00:00
-- url     : https://prove2.me/theorems/e7486f70-9962-526e-b8d7-d925f60ef4b6
-- title:
--   Going down for integral extensions of a normal domain
-- statement:
--   Let $R\subseteq S$ be domains with $S$ integral over $R$ and $R$ integrally closed. Then going down holds for $R\to S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Proposition 38.7 (tag 00H8), going down, p. 86. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u v

theorem Algebra.integral_extension_hasGoingDown
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegrallyClosed R] :
    Algebra.HasGoingDown R S := by sorry
