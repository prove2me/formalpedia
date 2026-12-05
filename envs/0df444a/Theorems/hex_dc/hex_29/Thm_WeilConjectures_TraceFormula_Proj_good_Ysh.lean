-- Prove2me | Theorems.hex_dc.hex_29.Thm_WeilConjectures_TraceFormula_Proj_good_Ysh
-- name    : WeilConjectures.TraceFormula.Proj.good_Ysh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:42:45.644608+00:00
-- url     : https://prove2.me/theorems/dc29bbe9-68b7-576e-9acd-9ff35ac96be0
-- title:
--   Restriction to the closed fibre over a strict henselization
-- statement:
--   For $Y$ a closed subscheme of projective space over $S$, restriction from the base change of $Y$ to $\mathcal O^{sh}_s$ to its closed fibre `Yκ f s` is bijective on cohomology of torsion sheaves (`Good (gκ f s)`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_50.hex_54.Def_WeilConjectures_TraceFormula_ProjStalk

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (N : ℕ)
  (j : Y ⟶ PS A N) [IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
include K hj

theorem WeilConjectures.TraceFormula.Proj.good_Ysh : Good (gκ f s) := by sorry
