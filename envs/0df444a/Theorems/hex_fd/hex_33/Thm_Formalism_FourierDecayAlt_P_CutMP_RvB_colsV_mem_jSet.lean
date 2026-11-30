-- Prove2me | Theorems.hex_fd.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_colsV_mem_jSet
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.colsV_mem_jSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:51:01.643617+00:00
-- url     : https://prove2.me/theorems/fd33fb2f-399f-53d6-8dc7-84bed159a270
-- title:
--   Rv B: cols V mem j Set
-- statement:
--   The Rv B construction uses the cols V mem j Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L207-L210

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.colsV_mem_jSet (t : Fin (k + 1)) : colsV k r t ∈ jSetR k r := by sorry
