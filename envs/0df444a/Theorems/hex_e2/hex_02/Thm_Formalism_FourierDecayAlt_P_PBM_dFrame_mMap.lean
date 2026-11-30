-- Prove2me | Theorems.hex_e2.hex_02.Thm_Formalism_FourierDecayAlt_P_PBM_dFrame_mMap
-- name    : Formalism.FourierDecayAlt.P.PBM.dFrame_mMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:50:00.062216+00:00
-- url     : https://prove2.me/theorems/e20208b2-35db-557c-b158-655304e12a79
-- title:
--   PBM: d Frame m Map
-- statement:
--   The PBM construction uses the d Frame m Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L339-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L339-L401

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBM.dFrame_mMap (S : B.RealPlaceData k (j + 0) Wp Wq) (S0 : B.RealPlaceData k 0 Wp Wq)
    (hz : S.z = liftVec k j 0 S0.z) (hz' : S.z' = liftVec k j 0 S0.z')
    (ν0 : Fin (2 * 0 + k + 1) → ℂ) (m0 : B.Mat k 0) (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : IsUnit Z.det)
    (γ0 : B.Mat k 0) (hγ0 : IsUnit γ0.det) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hZ0 : Zhat k 0 S0.z S0.z' γ0 = Matrix.of fun _ _ => ζ) (hD : D.IsDFrame S0 ν0 m0 γ0) :
    D.IsDFrame S (liftVec k j 0 ν0) (ιLev k j 0 m0) (mMap k j 0 Z γ0) := by sorry
