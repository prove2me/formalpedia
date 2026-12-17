-- Prove2me | Theorems.hex_e7.hex_99.Thm_GlobalTheory_Mem_Top_Bl_witMv_of_positionMv
-- name    : GlobalTheory.Mem.Top.Bl.witMv_of_positionMv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:27:27.401127+00:00
-- url     : https://prove2.me/theorems/e79920dd-6175-5834-9b23-d00b2adfacb2
-- title:
--   Bl: wit Mv of position Mv
-- statement:
--   The Bl construction uses the wit Mv of position Mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WitnessesPassAlongSetDivision.lean#L26-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WitnessesPassAlongSetDivision.lean#L26-L71

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_8c.hex_07.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotGeoClFalse
import Definitions.hex_a8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLocalDataTransportDivision
import Definitions.hex_b8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConcreteSplitPrimeAutomorphicDataDivisionLatticeStatement
import Definitions.hex_7a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelTaylorSeriesPreservedDivisionLatticeChangeStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaAutomorphicWeilDataPreservedDivisionLatticeStatement
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionLocalDataPreservedDivisionLatticeChangeStatement
import Definitions.hex_f9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistsThetaLatticesPreservedDivisionChangeStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WitnessesPassAlongSetDivision
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory.Mem.Db GlobalTheory.Mem.Top.Bl.WitTr
set_option maxHeartbeats 16000000

theorem GlobalTheory.Mem.Top.Bl.witMv_of_positionMv : ∀ 𝒮 : Slots, PositionMv 𝒮 → WitMv 𝒮 := by sorry
