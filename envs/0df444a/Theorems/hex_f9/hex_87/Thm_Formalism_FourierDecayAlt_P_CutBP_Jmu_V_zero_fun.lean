-- Prove2me | Theorems.hex_f9.hex_87.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_V_zero_fun
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.V_zero_fun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:19:39.037495+00:00
-- url     : https://prove2.me/theorems/f98719f7-1582-5dfe-bc6f-e18ab1da8eed
-- title:
--   Jmu: V zero fun
-- statement:
--   The Jmu construction uses the V zero fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L33-L38

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.V_zero_fun (p : KB.Pl P Wp Wq) (γ : C.LPt) : p.V (0 : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) γ = 0 := by sorry
