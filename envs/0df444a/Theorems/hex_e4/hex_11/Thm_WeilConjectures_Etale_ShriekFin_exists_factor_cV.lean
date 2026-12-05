-- Prove2me | Theorems.hex_e4.hex_11.Thm_WeilConjectures_Etale_ShriekFin_exists_factor_cV
-- name    : WeilConjectures.Etale.ShriekFin.exists_factor_cV
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:23.137537+00:00
-- url     : https://prove2.me/theorems/e4110465-00c4-59f4-882f-80ba8e9fef7e
-- title:
--   Points of $A\times_XY$ off the graph lie in the off-diagonal part
-- statement:
--   For $\pi:Y\to X$ finite étale, $a:A\to Y$ (universe $0$) and a field-valued point $z$ of $A\times_XY$ whose two maps to $Y$ differ (not on the graph of $a$), $z$ factors through the complement of the diagonal, i.e. through the off-diagonal part.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

theorem WeilConjectures.Etale.ShriekFin.exists_factor_cV {A : Scheme.{0}} (a : A ⟶ Y) {Ω : Type} [Field Ω]
    (z : Spec (.of Ω) ⟶ pullback (a ≫ π) π)
    (h : z ≫ pullback.snd (a ≫ π) π ≠ z ≫ pullback.fst (a ≫ π) π ≫ a) :
    ∃ z' : Spec (.of Ω) ⟶ pullback (pullback.snd a (pullback.fst π π))
        (jCompl (pullback.diagonal π)),
      z = z' ≫ pullback.fst _ _ ≫ (pullbackRightPullbackFstIso π π a).hom := by sorry
