-- Prove2me | Theorems.hex_f8.hex_b9.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_JSW_isOpen_OmX__9bb5bd2f0499
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_JSW_isOpen_OmX__9bb5bd2f0499
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:56.350924+00:00
-- url     : https://prove2.me/theorems/f8b95f7f-de0d-507a-80c0-c1eeee33d6a8
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE JSW is Open Om X  9bb5bd2f0499: P2 M Formalism Fourier Decay Alt P Cut SE JSW is Open Om X  9bb5bd2f0499
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE JSW is Open Om X  9bb5bd2f0499 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE JSW is Open Om X  9bb5bd2f0499 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L140-L144

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_JSW_isOpen_OmX__9bb5bd2f0499 (m : ℕ) : IsOpen (OmX m) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«JSW».«isOpen_OmX'» := P2M_Formalism_FourierDecayAlt_P_CutSE_JSW_isOpen_OmX__9bb5bd2f0499
