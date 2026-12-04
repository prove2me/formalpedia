-- Prove2me | Theorems.hex_ec.hex_61.Thm_Formalism_L2_SG_Pf_CarrierBase_transport_matrix_apply_anisotropic
-- name    : Formalism.L2.SG.Pf.CarrierBase.transport_matrix_apply_anisotropic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:43.933856+00:00
-- url     : https://prove2.me/theorems/ec61a17b-cc0a-534b-a342-ea6df7b90256
-- title:
--   Carrier Base: transport matrix apply anisotropic
-- statement:
--   The Carrier Base construction uses the transport matrix apply anisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L155-L157

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.CarrierBase.transport_matrix_apply_anisotropic : m0X X u u' v *ᵥ rv X.B.I v (X.zR u') =
    ((√(Tw (D := D) u' / Tw (D := D) u) : ℝ) : ℂ) • rv X.B.I v (X.zR u) := by sorry
