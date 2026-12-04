-- Prove2me | Theorems.hex_f1.hex_a0.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_single_last_smul
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.single_last_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:23.284151+00:00
-- url     : https://prove2.me/theorems/f1a0632b-8a56-501d-b126-212272a25ede
-- title:
--   Pt Rep Pf: single last smul
-- statement:
--   The Pt Rep Pf construction uses the single last smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfC.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfC.lean#L22-L26

import Mathlib
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Definitions.hex_8a.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.single_last_smul (L : Fin (r + 1)) (d : ℂ) : Pi.single L d = d • Pi.single L (1 : ℂ) := by sorry
