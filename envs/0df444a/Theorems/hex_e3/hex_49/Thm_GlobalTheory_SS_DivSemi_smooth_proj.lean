-- Prove2me | Theorems.hex_e3.hex_49.Thm_GlobalTheory_SS_DivSemi_smooth_proj
-- name    : GlobalTheory.SS.DivSemi.smooth_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:14:32.558277+00:00
-- url     : https://prove2.me/theorems/e3495ddf-18bd-530d-a68d-7674bf9a3652
-- title:
--   Div Semi: smooth proj
-- statement:
--   The Div Semi construction uses the smooth proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorusAbelianQuotientPDivisibleSmoothGroup.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorusAbelianQuotientPDivisibleSmoothGroup.lean#L22-L29

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b5.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosedStatement
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinityStatement
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusQuotientNoCocharacterStatement
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuasiFiniteAtGenericPointOfIsDominant
import Definitions.hex_23.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusAbelianQuotientPDivisibleSmoothGroup
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.DivSemi

theorem GlobalTheory.SS.DivSemi.smooth_proj {S : Scheme.{0}} {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {G B : Over S} [GrpObj G] [GrpObj B] {i : splitTorus S X ⟶ G} {q : G ⟶ B} (h : IsQuot i q) : Smooth q.left := by sorry
