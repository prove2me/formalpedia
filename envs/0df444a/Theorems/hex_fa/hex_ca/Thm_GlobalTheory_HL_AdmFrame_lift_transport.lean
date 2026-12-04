-- Prove2me | Theorems.hex_fa.hex_ca.Thm_GlobalTheory_HL_AdmFrame_lift_transport
-- name    : GlobalTheory.HL.AdmFrame.lift_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:13:04.530511+00:00
-- url     : https://prove2.me/theorems/facaa5e7-8159-58f8-a721-b7562e011583
-- title:
--   Adm Frame: lift transport
-- statement:
--   The Adm Frame construction uses the lift transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdmissibleIntegralFrameOfLocalTerms.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdmissibleIntegralFrameOfLocalTerms.lean#L40-L49

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_cf.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometryStatement
import Definitions.hex_e8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueFrameCongruencesUnitriangularIntegralStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedReferenceFrameCongruentUnitriangularStatement
import Definitions.hex_03.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdmissibleIntegralFrameOfLocalTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AdmFrame

theorem GlobalTheory.HL.AdmFrame.lift_transport (D : D7) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (Λ₁ Λ₂ : Submodule (𝓞 D.host.E) (VS D).V) (h : Formalism.HermitianLatticesTheory.gmap γ Λ₁ = Λ₂) {T : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (hL : IsLift Λ₁ F) : IsLift Λ₂ (mapLF γ F) := by sorry
