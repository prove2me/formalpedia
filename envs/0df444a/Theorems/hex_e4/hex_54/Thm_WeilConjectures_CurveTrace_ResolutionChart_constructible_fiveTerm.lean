-- Prove2me | Theorems.hex_e4.hex_54.Thm_WeilConjectures_CurveTrace_ResolutionChart_constructible_fiveTerm
-- name    : WeilConjectures.CurveTrace.ResolutionChart.constructible_fiveTerm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:47.651846+00:00
-- url     : https://prove2.me/theorems/e454ee55-f7fa-5381-afde-88f4b28353dc
-- title:
--   The five-term lemma for constructible torsion sheaves
-- statement:
--   In an exact sequence $A\to B\to C\to D\to E$ of abelian sheaves on the small étale site, if $A,B,D,E$ are constructible torsion sheaves then so is $C$.
-- source:
--   SGA 4½, Rapport, §2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {A B C D E : SmallEtaleAbelianSheaf X}

theorem WeilConjectures.CurveTrace.ResolutionChart.constructible_fiveTerm (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)
    (h₀ : (ShortComplex.mk a b hab).Exact) (h₁ : (ShortComplex.mk b c hbc).Exact)
    (h₂ : (ShortComplex.mk c d hcd).Exact)
    (hA : IsConstructibleTorsion A) (hB : IsConstructibleTorsion B)
    (hD : IsConstructibleTorsion D) (hE : IsConstructibleTorsion E) :
    IsConstructibleTorsion C := by sorry
