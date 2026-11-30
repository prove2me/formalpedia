-- Prove2me | Theorems.hex_de.hex_7e.Thm_GlobalTheory_exists_ker_int_matrix_four_of_torsion_lift
-- name    : GlobalTheory.exists_ker_int_matrix_four_of_torsion_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:34:20.354814+00:00
-- url     : https://prove2.me/theorems/de7e6f78-a47e-571e-9b90-29f32231dbd8
-- title:
--   Global Theory: exists ker int matrix four of torsion lift
-- statement:
--   The Global Theory construction uses the exists ker int matrix four of torsion lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsInvariantOfSplitZerosTorsion.lean#L25-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsInvariantOfSplitZerosTorsion.lean#L25-L86

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernelStatement
import Definitions.hex_11.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CardHomVanishingOfDiagBasis
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsInvariantOfSplitZerosTorsion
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
noncomputable section
open GlobalTheory

theorem GlobalTheory.exists_ker_int_matrix_four_of_torsion_lift {G G' : Type} [CommGroup G] [CommGroup G']
    (φ : G →* G') (N g m : ℕ) (hN : 1 ≤ N) (hm : m ∣ N) (ξ : Fin (N ^ (2 * g)) → G)
    (hξ : ∀ a, ξ a ^ N = 1) (hinj : Function.Injective fun a => φ (ξ a))
    (hker : ∀ u : G, u ^ N = 1 → φ u = 1 → u = 1)
    (hG : ∀ k : ℕ, k ∣ N → Nat.card {x : G' // x ^ k = 1} = k ^ (2 * g))
    (al : Matrix (Fin 4) (Fin 4) ℤ)
    (hal : al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    ∃ a : (Fin 4 → Fin (m ^ g)) → Fin 4 → Fin (N ^ (2 * g)), Function.Injective a ∧
      ∀ I c, ∏ r, ξ (a I r) ^ al r c = 1 := by sorry
