-- Prove2me | Theorems.hex_e3.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_Desc_descended_set_is_domain
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.descended_set_is_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:28.897833+00:00
-- url     : https://prove2.me/theorems/e38fa8fd-e957-5f11-ba08-b738846c8d3a
-- title:
--   Desc: descended set is domain
-- statement:
--   The Desc construction uses the descended set is domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecDesc.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecDesc.lean#L81-L95

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.descended_set_is_domain {z z' : Fin (2 * r + k + 1) → ℂ} (l : Fin r) {D₁ : Set (Mx k r)} (hD₁ : IsDom k r z z' l.succ D₁) :
    IsDom k r z z' l.castSucc (D0 k r l D₁) := by sorry
