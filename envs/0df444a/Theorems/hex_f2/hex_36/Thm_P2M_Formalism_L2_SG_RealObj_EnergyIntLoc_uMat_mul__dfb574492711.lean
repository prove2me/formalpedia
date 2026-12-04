-- Prove2me | Theorems.hex_f2.hex_36.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_mul__dfb574492711
-- name    : P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_mul__dfb574492711
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:47.180204+00:00
-- url     : https://prove2.me/theorems/f236df3a-d743-51bd-999e-dabc6754872f
-- title:
--   P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat mul  dfb574492711: P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat mul  dfb574492711
-- statement:
--   The P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat mul  dfb574492711 construction uses the P2 M Formalism L2 SG Real Obj Energy Int Loc u Mat mul  dfb574492711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UMatInvMul.lean#L40-L40

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MuNcHaar
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_mul__dfb574492711 {n : ℕ} {ε : Fin n → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by sorry

alias «Formalism».«L2».«SG».«RealObj».«EnergyIntLoc».«uMat_mul'» := P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_uMat_mul__dfb574492711
