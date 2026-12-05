-- Prove2me | Theorems.hex_f6.hex_82.Thm_WeilConjectures_Etale_maximalIdeal_le_radical_map_of_isIntegral
-- name    : WeilConjectures.Etale.maximalIdeal_le_radical_map_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:54.724132+00:00
-- url     : https://prove2.me/theorems/f6828bb9-510e-5539-93d1-ec4aac849d7c
-- title:
--   $\mathfrak m_S\subseteq\sqrt{\mathfrak m_{A_1}S}$ for $S$ integral local
-- statement:
--   Let $A_1\to S$ be an integral map of local rings. Then $\mathfrak m_S$ is contained in the radical of $\mathfrak m_{A_1}S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.20 (tag 00GT), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.maximalIdeal_le_radical_map_of_isIntegral (A₁ S : Type) [CommRing A₁] [IsLocalRing A₁]
    [CommRing S] [IsLocalRing S] [Algebra A₁ S] [Algebra.IsIntegral A₁ S] :
    maximalIdeal S ≤ ((maximalIdeal A₁).map (algebraMap A₁ S)).radical := by sorry
