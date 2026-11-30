-- Prove2me | Theorems.hex_f0.hex_e3.Thm_GlobalTheory_LineFinite_linearMap_comp_eq_on_smul_of_eq
-- name    : GlobalTheory.LineFinite.linearMap_comp_eq_on_smul_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:35:26.182402+00:00
-- url     : https://prove2.me/theorems/f0e3d922-52fb-5eff-813c-f7a260a7b59d
-- title:
--   Line Finite: linear Map comp eq on smul of eq
-- statement:
--   The Line Finite construction uses the linear Map comp eq on smul of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LinearMapCompEqOnSmulOfEq.lean#L112-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LinearMapCompEqOnSmulOfEq.lean#L112-L137

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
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
open GlobalTheory GlobalTheory.LineFinite

theorem GlobalTheory.LineFinite.linearMap_comp_eq_on_smul_of_eq {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ} {T : Fin N → K} (hT : LinearIndependent k T)
    (t : K) (a₁ a₂ : k) (β₁ β₂ c : Fin N → k) (ha : a₁ ≠ 0)
    (h₁ : (1 - t) * algebraMap k K a₁ + t * ∑ j, T j * algebraMap k K (β₁ j) = 0)
    (h₂ : (1 - t) * algebraMap k K a₂ + t * ∑ j, T j * algebraMap k K (β₂ j) = 0)
    (hc : ∑ j, c j * β₁ j = 0) : ∑ j, c j * β₂ j = 0 := by sorry
