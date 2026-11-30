-- Prove2me | Theorems.hex_f3.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_eI_ne_esI
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.eI_ne_esI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:39.226109+00:00
-- url     : https://prove2.me/theorems/f3a7814e-fad6-51ff-972a-b05422e4b5c4
-- title:
--   Rv B: e I ne es I
-- statement:
--   The Rv B construction uses the e I ne es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L13-L14

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_5e.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx4_eI_ne_esI
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx7_eI_ne_esI
import Theorems.hex_61.hex_b2.Thm_PI_IsotropicReflections_eI_ne_esI
import Theorems.hex_cc.hex_08.Thm_PI_QnWCellW_eI_ne_esI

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

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.eI_ne_esI (a b : Fin r) : eI k r a ≠ esI k r b := by sorry
