-- Prove2me | Theorems.hex_e4.hex_06.Thm_WeilConjectures_Etale_isUnramifiedAt_of_isLocalization_of_formallyUnramified
-- name    : WeilConjectures.Etale.isUnramifiedAt_of_isLocalization_of_formallyUnramified
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:52.037244+00:00
-- url     : https://prove2.me/theorems/e40622c9-b132-5690-b132-2cb39def8a9d
-- title:
--   Unramifiedness from a formally unramified localization
-- statement:
--   Let $W$ be an $O$-algebra and $S=T^{-1}W$ formally unramified over $O$. Then $W$ is unramified over $O$ at every prime disjoint from $T$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.7 (tag 02FM), p. 406. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isUnramifiedAt_of_isLocalization_of_formallyUnramified
    {O W S : Type*} [CommRing O] [CommRing W] [CommRing S] [Algebra O W] [Algebra O S]
    [Algebra W S] [IsScalarTower O W S] (T : Submonoid W) [IsLocalization T S]
    [Algebra.FormallyUnramified O S]
    (Q : Ideal W) [Q.IsPrime] (hQ : Disjoint (T : Set W) Q) : Algebra.IsUnramifiedAt O Q := by sorry
