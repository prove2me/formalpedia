-- Prove2me | Theorems.hex_e3.hex_0c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_theta0
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_theta0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:19.022493+00:00
-- url     : https://prove2.me/theorems/e30c6459-e05b-5605-ad03-9f359d328fef
-- title:
--   Elements of the chart ring are integral after multiplying by a power of the equation
-- statement:
--   With `QB` affine and $g_0$ cutting out the complement of $D_0$ in the chart over $B_0$: for every $c$ in `C0` there is $n$ with $g_0^n c$ integral over $B_0[X]$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'
variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
variable (g0 : B0[X])
  (hg0 : (cB i j hij B0) ⁻¹' Set.range (jB i0 B0) = {x | g0 ∉ x.asIdeal})
include hg0

theorem WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_theta0 (c : C0 i0 p i j hij B0) :
    letI := (theta0 i0 p i j hij B0).hom.toAlgebra
    ∃ n : ℕ, IsIntegral B0[X] ((theta0 i0 p i j hij B0).hom g0 ^ n * c) := by sorry
