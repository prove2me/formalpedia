-- Prove2me | Theorems.hex_f1.hex_ea.Thm_Formalism_L2_SG_Pf_Bridge_ptMatN_lptOf
-- name    : Formalism.L2.SG.Pf.Bridge.ptMatN_lptOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:56:44.190143+00:00
-- url     : https://prove2.me/theorems/f1ea4589-c7c6-5853-88c9-53956643d6eb
-- title:
--   Bridge: pt Mat N lpt Of
-- statement:
--   The Bridge construction uses the pt Mat N lpt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L74-L86

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {K : Type} [Field K] (σ : K →+* ℂ) (κ : ℂ) (r : ℕ)

theorem Formalism.L2.SG.Pf.Bridge.ptMatN_lptOf (hκ : star κ = -κ) (w : Formalism.MainNotions.S.Point K (r + 1)) :
    Formalism.FourierDecayAlt.D.ptMatN (lptOf σ κ r 0 w.1) (r + 1) =
      Matrix.diagonal (fun x : Fin (r + 1) => Af κ r x) * (Formalism.MainNotions.S.ptMat w).map σ *
        Matrix.diagonal (fun y : Fin (r + 1) => Bf κ r y) := by sorry
