-- Prove2me | Theorems.hex_e2.hex_d2.Thm_WeilConjectures_Etale_henselianLocalRing_of_surjective_nilpotent
-- name    : WeilConjectures.Etale.henselianLocalRing_of_surjective_nilpotent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:10.458216+00:00
-- url     : https://prove2.me/theorems/e2d280b7-4b67-5acf-9746-1a90d80279f8
-- title:
--   A henselian pair over a local ring with nilpotent maximal ideal is henselian local
-- statement:
--   Let $(R,J)$ be a henselian pair and $f:R\to T$ surjective with kernel $J$, $T$ local with nilpotent maximal ideal. Then $R$ is a henselian local ring.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Section 11 (Henselian pairs), p. 28–32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
universe u

theorem WeilConjectures.Etale.henselianLocalRing_of_surjective_nilpotent {R T : Type*} [CommRing R] [CommRing T]
    (J : Ideal R) [HenselianRing R J] [IsLocalRing T] (f : R →+* T)
    (hf : Function.Surjective f) (hker : RingHom.ker f = J) (k : ℕ)
    (hk : maximalIdeal T ^ k = ⊥) : HenselianLocalRing R := by sorry
