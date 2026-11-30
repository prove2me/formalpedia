-- Prove2me | Theorems.hex_f9.hex_1f.Thm_GlobalTheory_SectionAut_rho_injective
-- name    : GlobalTheory.SectionAut.rho_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:47:58.686811+00:00
-- url     : https://prove2.me/theorems/f91f916d-88e6-5a62-b155-e15b12b27017
-- title:
--   Section Aut: rho injective
-- statement:
--   The Section Aut construction uses the rho injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsAutomorphismOfMultiplicativeSectionFamily.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsAutomorphismOfMultiplicativeSectionFamily.lean#L87-L91

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_cc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingAutOfRelAmple
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperAndRelAmpleLPow
import Definitions.hex_05.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivPow
import Definitions.hex_4f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAutomorphismOfMultiplicativeSectionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SectionAut

theorem GlobalTheory.SectionAut.rho_injective {X Y : Scheme.{0}} (L : LB X) (p : Y ⟶ X) (N : ℤ) (j : Fin 1 → L.ι) :
    Function.Injective (rho L p N j) := by sorry
