-- Prove2me | Theorems.hex_f5.hex_71.Thm_GlobalTheory_HomExtExamples_homExtendsOverDVR_holds
-- name    : GlobalTheory.HomExtExamples.homExtendsOverDVR_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:10.505991+00:00
-- url     : https://prove2.me/theorems/f5716ffd-c82c-507c-9383-55583d98823f
-- title:
--   Hom Ext Examples: hom Extends Over DVR holds
-- statement:
--   The Hom Ext Examples construction uses the hom Extends Over DVR holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/HomExtendsOverDVRHolds.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/HomExtendsOverDVRHolds.lean#L13-L14

import Mathlib
import Definitions.hex_41.hex_56.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_HomExtendsOverDVR
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_HomExtendsOverDVRHolds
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
open ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.HomExtExamples

theorem GlobalTheory.HomExtExamples.homExtendsOverDVR_holds : GlobalTheory.IndefiniteRowSideFullHecke.HomExtensionOverDVR.HomExtendsOverDVR := by sorry
