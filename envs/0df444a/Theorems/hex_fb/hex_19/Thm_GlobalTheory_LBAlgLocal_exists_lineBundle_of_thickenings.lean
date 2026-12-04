-- Prove2me | Theorems.hex_fb.hex_19.Thm_GlobalTheory_LBAlgLocal_exists_lineBundle_of_thickenings
-- name    : GlobalTheory.LBAlgLocal.exists_lineBundle_of_thickenings
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:53.021151+00:00
-- url     : https://prove2.me/theorems/fb1936b2-d512-54ff-9137-9ecfbc1cfd0b
-- title:
--   LBAlg Local: exists line Bundle of thickenings
-- statement:
--   The LBAlg Local construction uses the exists line Bundle of thickenings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLineBundleOfThickenings.lean#L40-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLineBundleOfThickenings.lean#L40-L85

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_db.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfLeChart
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLineBundleOfThickenings
import Definitions.hex_79.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompatibleSectionsThickeningsLocalRing
import Definitions.hex_e0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLbOfGeneratedSystem
import Definitions.hex_75.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfThickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_31.hex_7f.Thm_GlobalTheory_LBAlg_exists_lineBundle_of_thickenings
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LBAlgLocal
open GlobalTheory.MorAlg GlobalTheory.LBAlg

theorem GlobalTheory.LBAlgLocal.exists_lineBundle_of_thickenings : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≠ ⊤ → IsAdicComplete I R → ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → ∀ (B : Over (Spec (CommRingCat.of R))) (b : ∀ e, (Y e).left ⟶ B.left), IsProjBy B.hom → Flat B.hom → (∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e)) → (∀ e, β e ≫ b (e + 1) = b e) → ∀ (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))), (∀ e, (N e).IsLB ∧ (v e).IsGen) → ∃ M : LB B.left, M.IsLB ∧ ∀ e, LBIso (N e) (M.pull (b e)) := by sorry
