-- Prove2me | Theorems.hex_de.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_rowsNv_val
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.rowsNv_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:21:10.812459+00:00
-- url     : https://prove2.me/theorems/de2c424c-d36b-5b52-a605-9124e10edb27
-- title:
--   Step B: rows Nv val
-- statement:
--   The Step B construction uses the rows Nv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L19-L22

import Definitions.hex_0c.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepBRules
import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_4c.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.rowsNv_val (l : Fin (r + 1)) (s : Fin (k + 1)) (j : Fin (r - l.val + k)) :
    (rowsNv k r l s j).val = if j.val < s.val then r + j.val else r + j.val + 1 := by sorry
