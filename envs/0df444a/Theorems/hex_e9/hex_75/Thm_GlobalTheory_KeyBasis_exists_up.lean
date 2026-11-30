-- Prove2me | Theorems.hex_e9.hex_75.Thm_GlobalTheory_KeyBasis_exists_up
-- name    : GlobalTheory.KeyBasis.exists_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:21:42.26581+00:00
-- url     : https://prove2.me/theorems/e9759e3c-c34e-5a21-a1a8-b71610bf1725
-- title:
--   Key Basis: exists up
-- statement:
--   The Key Basis construction uses the exists up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/BasisPowerSectionsLocalBaseChange.lean#L191-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/BasisPowerSectionsLocalBaseChange.lean#L191-L224

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw (pw isLB_pw)
open GlobalTheory.SectionLimit
variable {X Y Z : Scheme.{0}} {L : LB X} {M : LB Y} {C : Type} [CommRing C] {n N : ℕ}

theorem GlobalTheory.KeyBasis.exists_up (hL : L.IsLB) (hM : M.IsLB) {φ : Y ⟶ X} {w : LB.Iso M (L.pull φ)} (hw : w.IsGen)
    (a : LB.Sec (pw M (n : ℤ))) : ∃ s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => (n : ℤ))),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (i : M.ι), φ (r z) ∈ L.U j → r z ∈ M.U i →
      gs r z (LB.wchart L (fun _ : Fin 1 => φ) (fun _ => j)) (s.f fun _ => j) =
        (gw w r z j i ^ n).val * gs r z (M.U i) (a.f i) := by sorry
