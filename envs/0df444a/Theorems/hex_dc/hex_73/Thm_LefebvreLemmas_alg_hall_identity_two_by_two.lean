-- Prove2me | Theorems.hex_dc.hex_73.Thm_LefebvreLemmas_alg_hall_identity_two_by_two
-- name    : LefebvreLemmas.alg_hall_identity_two_by_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.984041+00:00
-- url     : https://prove2.me/theorems/dc730f22-692f-5dbe-ba22-89724099a054
-- title:
--   Hall identity two by two
-- statement:
--   For $2 \times 2$ matrices $A, B, C$ over a commutative ring, the square of the commutator
--   $[A,B] = AB - BA$ commutes with $C$: $[[A,B]^2, C] = 0$ (Wagner–Hall identity). In fact
--   $[A,B]^2 = -\det([A,B])\, I$ since $[A,B]$ has trace $0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore: the Wagner–Hall polynomial identity of the 2x2 matrix algebra (cf. Drensky, Free Algebras and PI-Algebras, Ch. on identities of M_2).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_hall_identity_two_by_two {R : Type*} [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R) :
    (A * B - B * A) * (A * B - B * A) * C = C * ((A * B - B * A) * (A * B - B * A)) := by sorry
end LefebvreLemmas
