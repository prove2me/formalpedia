-- Prove2me | Theorems.hex_e4.hex_27.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_Ap_cs__659d37083ad6
-- name    : P2M_Formalism_FourierDecayAlt_P_PBI_Ap_cs__659d37083ad6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:04:34.824686+00:00
-- url     : https://prove2.me/theorems/e427f930-dfe2-4a25-8539-7aa36ba2c3d7
-- title:
--   P2 M Formalism Fourier Decay Alt P PBI Ap cs  659d37083ad6: P2 M Formalism Fourier Decay Alt P PBI Ap cs  659d37083ad6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBI Ap cs  659d37083ad6 construction uses the P2 M Formalism Fourier Decay Alt P PBI Ap cs  659d37083ad6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsMeasurableSection.lean#L36-L37

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem P2M_Formalism_FourierDecayAlt_P_PBI_Ap_cs__659d37083ad6 (d : Fin (r + 1)) (c : Fin r) : Ap T' d c.castSucc = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBI».«Ap_cs'» := P2M_Formalism_FourierDecayAlt_P_PBI_Ap_cs__659d37083ad6
