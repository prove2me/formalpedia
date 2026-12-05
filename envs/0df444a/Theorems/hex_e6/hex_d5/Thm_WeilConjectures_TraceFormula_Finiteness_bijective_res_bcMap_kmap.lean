-- Prove2me | Theorems.hex_e6.hex_d5.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_res_bcMap_kmap
-- name    : WeilConjectures.TraceFormula.Finiteness.bijective_res_bcMap_kmap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:45:28.634859+00:00
-- url     : https://prove2.me/theorems/e6d5c164-605b-505e-8c3e-cd42bde3e6eb
-- title:
--   Restriction along an algebraic extension of separably closed fields
-- statement:
--   For $A\to A'$ surjective and a sheaf $F$ on $\mathbb P^1$ over the residue field of the strict henselization at $s'\circ g_A$, the restriction map in degree $q$ along the base change of $\mathbb P^1$ by `kmap` is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

theorem WeilConjectures.TraceFormula.Finiteness.bijective_res_bcMap_kmap (hA : Function.Surjective (algebraMap A A'))
    (F : SmallEtaleAbelianSheaf (P1 (HigherDirectImage.Curve.kap (s' ≫ gA A A')))) (q : ℕ) :
    letI := (kmap A s').toAlgebra
    Function.Bijective (GabberAffine.res
      (P1.bcMap (HigherDirectImage.Curve.kap (s' ≫ gA A A')) (HigherDirectImage.Curve.kap s')) F q) := by sorry
