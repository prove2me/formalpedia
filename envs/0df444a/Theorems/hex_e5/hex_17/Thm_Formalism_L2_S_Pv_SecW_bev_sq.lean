-- Prove2me | Theorems.hex_e5.hex_17.Thm_Formalism_L2_S_Pv_SecW_bev_sq
-- name    : Formalism.L2.S.Pv.SecW.bev_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:43.682045+00:00
-- url     : https://prove2.me/theorems/e51721c5-fdf1-57c7-b14d-f50504d26ad5
-- title:
--   Sec W: bev sq
-- statement:
--   The Sec W construction uses the bev sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SecWLoc.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SecWLoc.lean#L54-L59

import Mathlib
import Definitions.hex_f3.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWFrame
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_40.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWLoc
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SecW
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
variable {n r k : ℕ}
variable {sc T T' : ℝ} {c : Fin (r + 1) → ℂ}

theorem Formalism.L2.S.Pv.SecW.bev_sq (hT : 0 < T) (hg : 0 < ‖c (Fin.last r)‖ ^ 2 - T * T') :
    conj (bev T T' c) * bev T T' c = ((‖c (Fin.last r)‖ ^ 2 / T - T' : ℝ) : ℂ) := by sorry
