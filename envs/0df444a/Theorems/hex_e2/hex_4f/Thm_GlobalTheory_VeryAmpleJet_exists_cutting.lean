-- Prove2me | Theorems.hex_e2.hex_4f.Thm_GlobalTheory_VeryAmpleJet_exists_cutting
-- name    : GlobalTheory.VeryAmpleJet.exists_cutting
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:22:07.823885+00:00
-- url     : https://prove2.me/theorems/e24f5225-852d-582a-b5b7-011e067399fa
-- title:
--   Very Ample Jet: exists cutting
-- statement:
--   The Very Ample Jet construction uses the exists cutting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SectionsSeparatePointsAndTangents.lean#L169-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/SectionsSeparatePointsAndTangents.lean#L169-L209

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSymmetricInterpolating
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsSquareDetComparisonScaleSec
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.VeryAmpleJet
open GlobalTheory.KeyKa.EtBaseChange GlobalTheory.PointInterp
variable {T K : Type} [CommRing T] [Field K] {X : Scheme.{0}}

theorem GlobalTheory.VeryAmpleJet.exists_cutting (f : X ⟶ Sp K) {H : LB X} {m : ℕ} {s : Fin (m + 1) → LB.Sec H} (hs : VeryAmpleBy f H s)
    (p : Sp K ⟶ X) (hp : p ≫ f = 𝟙 _) (l : H.ι) (hl : ⊤ ≤ p ⁻¹ᵁ H.U l) :
    (∃ σ : LB.Sec H, valT p (H.U l) (σ.f l) ≠ 0) ∧
    ∃ t : Fin (m + 1) → LB.Sec H, (∀ j, valT p (H.U l) ((t j).f l) = 0) ∧
      ∀ w w' : Sp T ⟶ X, w ≫ f = w' ≫ f → (∀ U, ⊤ ≤ p ⁻¹ᵁ U → ⊤ ≤ w ⁻¹ᵁ U) → (∀ U, ⊤ ≤ p ⁻¹ᵁ U → ⊤ ≤ w' ⁻¹ᵁ U) →
        (∀ j, valT w (H.U l) ((t j).f l) = 0) → (∀ j, valT w' (H.U l) ((t j).f l) = 0) → w = w' := by sorry
