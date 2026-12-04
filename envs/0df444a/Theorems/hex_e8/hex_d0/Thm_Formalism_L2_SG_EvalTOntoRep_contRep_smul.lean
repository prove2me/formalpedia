-- Prove2me | Theorems.hex_e8.hex_d0.Thm_Formalism_L2_SG_EvalTOntoRep_contRep_smul
-- name    : Formalism.L2.SG.EvalTOntoRep.contRep_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:55:31.116155+00:00
-- url     : https://prove2.me/theorems/e8d03f38-a184-5939-99b9-83e816537f59
-- title:
--   Eval TOnto Rep: cont Rep smul
-- statement:
--   The Eval TOnto Rep construction uses the cont Rep smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTOntoRep.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTOntoRep.lean#L64-L66

import Mathlib
import Definitions.hex_f4.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTReg
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOntoRep
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.EvalTOntoRep.contRep_smul (a : ℂ) {f : L2X X} {φ : X.B.I.GA → ℂ} (h : IsContRep X f φ) :
    IsContRep X (a • f) (a • φ) := by sorry
