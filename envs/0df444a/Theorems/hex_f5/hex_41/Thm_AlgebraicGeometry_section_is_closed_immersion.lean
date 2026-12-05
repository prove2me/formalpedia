-- Prove2me | Theorems.hex_f5.hex_41.Thm_AlgebraicGeometry_section_is_closed_immersion
-- name    : AlgebraicGeometry.section_is_closed_immersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:13:56.987792+00:00
-- url     : https://prove2.me/theorems/f541cf47-23ef-51b1-bfce-aaacf4d63d29
-- title:
--   A section of a separated morphism is a closed immersion
-- statement:
--   If $p:X\to S$ is separated and $s$ is a section of $p$, then $s$ is a closed immersion.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Section 21 (Separation axioms), Lemmas 21.10 (tag 01KS) and 21.11 (tag 01KT), p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem AlgebraicGeometry.section_is_closed_immersion {X S : Scheme.{u}} (p : X ⟶ S)
    [hp : IsSeparated p] (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsClosedImmersion s := by sorry
