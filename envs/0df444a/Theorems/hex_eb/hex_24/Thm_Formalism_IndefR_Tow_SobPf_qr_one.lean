-- Prove2me | Theorems.hex_eb.hex_24.Thm_Formalism_IndefR_Tow_SobPf_qr_one
-- name    : Formalism.IndefR.Tow.SobPf.qr_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:27:26.13267+00:00
-- url     : https://prove2.me/theorems/eb244cab-4823-591f-9219-fb37dda79c26
-- title:
--   Sob Pf: qr one
-- statement:
--   The Sob Pf construction uses the qr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKer.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKer.lean#L40-L42

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.qr_one : qr (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by sorry
