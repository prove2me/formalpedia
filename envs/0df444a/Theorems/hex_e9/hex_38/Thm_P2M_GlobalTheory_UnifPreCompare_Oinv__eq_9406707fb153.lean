-- Prove2me | Theorems.hex_e9.hex_38.Thm_P2M_GlobalTheory_UnifPreCompare_Oinv__eq_9406707fb153
-- name    : P2M_GlobalTheory_UnifPreCompare_Oinv__eq_9406707fb153
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:50.052005+00:00
-- url     : https://prove2.me/theorems/e938b7ae-e6e4-4882-9f37-1bed73555920
-- title:
--   P2 M Global Theory Unif Pre Compare Oinv  eq 9406707fb153: P2 M Global Theory Unif Pre Compare Oinv  eq 9406707fb153
-- statement:
--   The P2 M Global Theory Unif Pre Compare Oinv  eq 9406707fb153 construction uses the P2 M Global Theory Unif Pre Compare Oinv  eq 9406707fb153 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LiftThreeOverMapComp.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LiftThreeOverMapComp.lean#L123-L123

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_SeparatedSymmetricModel
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPreCompare
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SeparatedSymmetricModel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {e : ℕ}

theorem P2M_GlobalTheory_UnifPreCompare_Oinv__eq_9406707fb153 : Oinvε = CanonicalRigidImages.oεinv := by sorry

alias «GlobalTheory».«UnifPreCompare».«Oinvε_eq» := P2M_GlobalTheory_UnifPreCompare_Oinv__eq_9406707fb153
