-- Prove2me | Theorems.hex_e6.hex_29.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSOpA_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDSOpA_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:03:23.038505+00:00
-- url     : https://prove2.me/theorems/e629a1cd-1066-51ce-b5f4-f96985645c9a
-- title:
--   Cut SE: r DSOp A of parts
-- statement:
--   The Cut SE construction uses the r DSOp A of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpA.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpA.lean#L61-L72

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rDSOpA_of_parts (hP : RDSPolyProp) (hG : RDSAGrp) (hR : RDSARad) (hLoc : RDSALoc) : RDSOpA := by sorry
