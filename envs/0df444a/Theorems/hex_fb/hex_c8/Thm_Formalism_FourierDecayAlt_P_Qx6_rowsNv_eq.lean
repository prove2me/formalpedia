-- Prove2me | Theorems.hex_fb.hex_c8.Thm_Formalism_FourierDecayAlt_P_Qx6_rowsNv_eq
-- name    : Formalism.FourierDecayAlt.P.Qx6.rowsNv_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:20.812143+00:00
-- url     : https://prove2.me/theorems/fbc83994-8f1a-525f-86df-d465d9ff095a
-- title:
--   Qx6: rows Nv eq
-- statement:
--   The Qx6 construction uses the rows Nv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L299-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L299-L311

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
open Matrix

theorem Formalism.FourierDecayAlt.P.Qx6.rowsNv_eq (l : Fin r) (hl : l.val + 1 = r) (s : Fin (k + 1)) :
    Formalism.FourierDecayAlt.P.CutMP.rowsNv k r l.castSucc s =
      (posL k r l.castSucc ∘ bS (v0 k l ∘ skip1 (Fin.cast (mdim_lastL l hl) s)) (es0 k l)) ∘
        Fin.cast (hlenL (k := k) l hl) := by sorry
