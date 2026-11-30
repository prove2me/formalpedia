-- Prove2me | Theorems.hex_e2.hex_fd.Thm_P2M_GlobalTheory_ThetaToObj_add_nsmul__fdb814708272
-- name    : P2M_GlobalTheory_ThetaToObj_add_nsmul__fdb814708272
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:47.84077+00:00
-- url     : https://prove2.me/theorems/e2fd73be-fce1-40c0-a7f2-f52f7e951eb5
-- title:
--   P2 M Global Theory Theta To Obj add nsmul  fdb814708272: P2 M Global Theory Theta To Obj add nsmul  fdb814708272
-- statement:
--   The P2 M Global Theory Theta To Obj add nsmul  fdb814708272 construction uses the P2 M Global Theory Theta To Obj add nsmul  fdb814708272 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsGrpPullbackOfIso.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsGrpPullbackOfIso.lean#L27-L31

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_55.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaToObj
variable {Q L : Type} [AddCommGroup L] {n : ℕ}

theorem P2M_GlobalTheory_ThetaToObj_add_nsmul__fdb814708272 [Group Q] {f : L → Q} (hf : ∀ x y, f (x + y) = f x * f y) (m : ℕ) (x : L) :
    f (m • x) = f x ^ m := by sorry

alias «GlobalTheory».«ThetaToObj».«add_nsmul'» := P2M_GlobalTheory_ThetaToObj_add_nsmul__fdb814708272
