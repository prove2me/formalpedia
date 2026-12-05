-- Prove2me | Theorems.hex_e5.hex_e3.Thm_WeilConjectures_Etale_bijective_comp_commRingCat
-- name    : WeilConjectures.Etale.bijective_comp_commRingCat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:31.503607+00:00
-- url     : https://prove2.me/theorems/e5e3a42f-a7f7-51a1-9d51-eb80c15b4b67
-- title:
--   Composition of bijective ring maps
-- statement:
--   The composite of two bijective maps of commutative rings is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.bijective_comp_commRingCat {A B C : CommRingCat.{0}} (a : A ⟶ B) (b : B ⟶ C)
    (ha : Function.Bijective a) (hb : Function.Bijective b) : Function.Bijective (a ≫ b) := by sorry
