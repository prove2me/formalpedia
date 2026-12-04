-- Prove2me | Theorems.hex_e2.hex_e2.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_continuous_hsVec__7ee32ccce039
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_continuous_hsVec__7ee32ccce039
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:49:26.398491+00:00
-- url     : https://prove2.me/theorems/e2e2d645-6375-5719-89c2-b9754313d0a9
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE continuous hs Vec  7ee32ccce039: P2 M Formalism Fourier Decay Alt P Cut SE continuous hs Vec  7ee32ccce039
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE continuous hs Vec  7ee32ccce039 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE continuous hs Vec  7ee32ccce039 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L117-L121

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_continuous_hsVec__7ee32ccce039 : Continuous (fun A : Wq →L[ℂ] Wp => B.hsVec A) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«continuous_hsVec'» := P2M_Formalism_FourierDecayAlt_P_CutSE_continuous_hsVec__7ee32ccce039
