-- Prove2me | Theorems.hex_e3.hex_ea.Thm_GlobalTheory_FunObj_isSelfDualE_latOf
-- name    : GlobalTheory.FunObj.isSelfDualE_latOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:11:53.059182+00:00
-- url     : https://prove2.me/theorems/e3ea8fb6-1e5c-5b09-b788-c8f9a9206f37
-- title:
--   Fun Obj: is Self Dual E lat Of
-- statement:
--   The Fun Obj construction uses the is Self Dual E lat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GridTestLatticeLargestSlopeBound.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GridTestLatticeLargestSlopeBound.lean#L183-L188

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid GlobalTheory.TestLat
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GlobalTheory.ChiGrid.GridData L sc)
variable {G}
variable (G)
variable {G}
variable (G)

theorem GlobalTheory.FunObj.isSelfDualE_latOf (g : UA D.sp.cm (Xp G).gram) :
    IsSelfDualE (D.sp.cm.sig : D.host.E →+* D.host.E) (Xp G).gram (latOf G g) := by sorry
