-- Prove2me | Theorems.hex_e1.hex_f4.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_cmul
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.ZOp.cmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:36:30.381346+00:00
-- url     : https://prove2.me/theorems/e1f4e461-6143-5f75-9a6b-63475340e39e
-- title:
--   ZOp: cmul
-- statement:
--   The ZOp construction uses the cmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L101-L114

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.ZOp.cmul {T : (MJ j → E) → MJ j → E} (hT : ZOp T) {c : MJ j → ℂ}
    (hc : ContDiffOn ℝ ∞ c {Z | Z.det ≠ 0}) : ZOp (fun h Z => c Z • T h Z) := by sorry
