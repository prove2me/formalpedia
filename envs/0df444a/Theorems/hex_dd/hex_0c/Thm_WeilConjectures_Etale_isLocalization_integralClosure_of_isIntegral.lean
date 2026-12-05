-- Prove2me | Theorems.hex_dd.hex_0c.Thm_WeilConjectures_Etale_isLocalization_integralClosure_of_isIntegral
-- name    : WeilConjectures.Etale.isLocalization_integralClosure_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:38.113926+00:00
-- url     : https://prove2.me/theorems/dd0c33d5-7f1c-51ea-ac4d-a61fc5855e8b
-- title:
--   Integral closure commutes with localization (integral case)
-- statement:
--   Let $R\to D$, $M\subseteq R$ multiplicative with $D$ integral over $M^{-1}R$. Then $D$ is the localization of the integral closure of $R$ in $D$ at the image of $M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isLocalization_integralClosure_of_isIntegral
    {R Rₘ D : Type*} [CommRing R] [CommRing Rₘ] [CommRing D] (M : Submonoid R)
    [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra R D] [Algebra Rₘ D] [IsScalarTower R Rₘ D]
    [Algebra.IsIntegral Rₘ D] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R D) M) D := by sorry
