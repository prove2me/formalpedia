-- Prove2me | Theorems.hex_f6.hex_b5.Thm_WeilConjectures_CurveTrace_constructible_stalk_finite
-- name    : WeilConjectures.CurveTrace.constructible_stalk_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:10.479312+00:00
-- url     : https://prove2.me/theorems/f6b57ea5-707d-59a9-b910-e6fa977c9bd6
-- title:
--   Stalks of constructible sheaves are finite
-- statement:
--   For a constructible torsion abelian sheaf $F$ on $X_{ét}$ (universe $0$) and a geometric point $s$ with separably closed field, the stalk $F_s$ is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X) (hF : IsConstructibleTorsion F)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
include hF

theorem WeilConjectures.CurveTrace.constructible_stalk_finite : Finite ((sf (Scheme.pointSmallEtale s)).obj F) := by sorry
