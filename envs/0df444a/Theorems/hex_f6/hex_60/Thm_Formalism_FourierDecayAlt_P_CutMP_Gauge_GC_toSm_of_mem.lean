-- Prove2me | Theorems.hex_f6.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_of_mem
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.toSm_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:12:26.274941+00:00
-- url     : https://prove2.me/theorems/f66066b1-d53b-58fb-a1d9-e6ef7f50bddb
-- title:
--   GC: to Sm of mem
-- statement:
--   The GC construction uses the to Sm of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCAsm.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCAsm.lean#L10-L13

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_49.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCAsm
import Theorems.hex_f8.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_toSm_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.toSm_of_mem (P : M.Par) {u : MA.Qp P.r P.TT → ℂ} (h : u ∈ MA.smSub P.r P.TT) (q : MA.Qp P.r P.TT) :
    (MA.toSm P u : MA.Qp P.r P.TT → ℂ) q = u q := by sorry
