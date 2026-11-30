-- Prove2me | Theorems.hex_f6.hex_59.Thm_GlobalTheory_DimCut_exists_ltSeries_of_anti
-- name    : GlobalTheory.DimCut.exists_ltSeries_of_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:34:36.130999+00:00
-- url     : https://prove2.me/theorems/f6598a87-5f1b-5e24-8e82-fc815e902b56
-- title:
--   Dim Cut: exists lt Series of anti
-- statement:
--   The Dim Cut construction uses the exists lt Series of anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/TopologicalKrullDimLeOfFiniteCommonZeros.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/TopologicalKrullDimLeOfFiniteCommonZeros.lean#L22-L52

import Mathlib
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.DimCut

theorem GlobalTheory.DimCut.exists_ltSeries_of_anti {R α : Type*} [CommRing R] [IsNoetherianRing R] [Preorder α]
    (φ : PrimeSpectrum R → α) (hφ : ∀ a b, φ b ≤ φ a ↔ a ≤ b) (p : LTSeries α) (P : Fin (p.length + 1) → PrimeSpectrum R)
    (hP : ∀ i, φ (P i) = p i) (g : R) (hg : g ∈ (P 0).asIdeal) (hp : p.length ≠ 0) :
    ∃ (q : LTSeries α) (a : PrimeSpectrum R), q.length + 1 = p.length ∧ q.last = φ a ∧ q.last ≤ p.last ∧
      g ∈ a.asIdeal := by sorry
