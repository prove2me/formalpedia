-- Prove2me | Theorems.hex_ec.hex_4a.Thm_GlobalTheory_RelBasisFibre_exists_down
-- name    : GlobalTheory.RelBasisFibre.exists_down
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:30:25.649979+00:00
-- url     : https://prove2.me/theorems/ec4abf89-8982-404a-9cbe-50ea53278d4f
-- title:
--   Rel Basis Fibre: exists down
-- statement:
--   The Rel Basis Fibre construction uses the exists down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/BasisBaseChangeRelativeBasisPulledBackSections.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/BasisBaseChangeRelativeBasisPulledBackSections.lean#L40-L70

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IndepOnEmpty
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_32.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisBaseChangeRelativeBasisPulledBackSections
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelBasisFibre
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw (pw isLB_pw)
open GlobalTheory.RelBasis GlobalTheory.KeyBasis
variable {X Y : Scheme.{0}} {L : LB X} {M : LB Y} {C : Type} [CommRing C] {n N : ℕ}
  {φ : Y ⟶ X} {w : LB.Iso M (L.pull φ)}

theorem GlobalTheory.RelBasisFibre.exists_down (hL : L.IsLB) (hM : M.IsLB) (hw : w.IsGen) (V : Y.Opens) (hV : ∀ y, y ∈ V)
    (σ : ∀ j : L.ι, Γ(Y, V ⊓ φ ⁻¹ᵁ L.U j))
    (hσ : ∀ (y : Y) (j j' : L.ι), φ y ∈ L.U j → φ y ∈ L.U j' →
      gs (𝟙 Y) y _ (σ j) = (gm φ y (L.U j ⊓ L.U j') (L.g j j') ^ (n : ℤ)).val * gs (𝟙 Y) y _ (σ j')) :
    ∃ s : LB.Sec (pw M (n : ℤ)), ∀ (y : Y) (j : L.ι) (i : M.ι), φ y ∈ L.U j → y ∈ M.U i →
      gs (𝟙 Y) y _ (σ j) = (gw w (𝟙 Y) y j i ^ n).val * gs (𝟙 Y) y (M.U i) (s.f i) := by sorry
