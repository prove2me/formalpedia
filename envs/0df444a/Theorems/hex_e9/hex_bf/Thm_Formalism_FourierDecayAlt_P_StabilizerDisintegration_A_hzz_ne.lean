-- Prove2me | Theorems.hex_e9.hex_bf.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_hzz_ne
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.hzz_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:00:20.571488+00:00
-- url     : https://prove2.me/theorems/e9bf7dae-4cc4-5ae3-bbef-c4ff3ab8a95c
-- title:
--   A: hzz ne
-- statement:
--   The A construction uses the hzz ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L417-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L417-L419

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_e0.hex_26.Thm_Formalism_FourierDecayAlt_P_C2x5_hzz_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.hzz_ne {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) : herm (Hpk k r) z z ≠ 0 := by sorry
