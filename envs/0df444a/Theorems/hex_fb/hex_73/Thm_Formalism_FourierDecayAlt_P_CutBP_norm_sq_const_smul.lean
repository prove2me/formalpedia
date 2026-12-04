-- Prove2me | Theorems.hex_fb.hex_73.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_const_smul
-- name    : Formalism.FourierDecayAlt.P.CutBP.norm_sq_const_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:05:40.479157+00:00
-- url     : https://prove2.me/theorems/fb7356ad-708d-51ae-8943-dda8221d026e
-- title:
--   Cut BP: norm sq const smul
-- statement:
--   The Cut BP construction uses the norm sq const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L125-L129

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.norm_sq_const_smul (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (c : ℂ) :
    TBB.jN2 p (fun g => c • F g) = ENNReal.ofReal (‖c‖ ^ 2) * TBB.jN2 p F := by sorry
