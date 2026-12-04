-- Prove2me | Theorems.hex_e4.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_sob1__d38fb6db6a3b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_sob1__d38fb6db6a3b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:01:03.535274+00:00
-- url     : https://prove2.me/theorems/e4d89336-8be5-5e88-90ac-e7c8683a0ed4
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE sob1  d38fb6db6a3b: P2 M Formalism Fourier Decay Alt P Cut SE sob1  d38fb6db6a3b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE sob1  d38fb6db6a3b construction uses the P2 M Formalism Fourier Decay Alt P Cut SE sob1  d38fb6db6a3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L78-L87

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_sob1__d38fb6db6a3b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {φ φ' : ℝ → E}
    (hd : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hc : ContinuousOn φ' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖φ x‖ ^ 2 ≤ 2 / (b - a) * (∫ y in Icc a b, ‖φ y‖ ^ 2) + 8 * (b - a) * ∫ y in Icc a b, ‖φ' y‖ ^ 2 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«sob1'» := P2M_Formalism_FourierDecayAlt_P_CutSE_sob1__d38fb6db6a3b
