-- Prove2me | Theorems.hex_fa.hex_35.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_isUnit_det
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.isUnit_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:38.409069+00:00
-- url     : https://prove2.me/theorems/fa35db19-e20c-50be-a6fc-41d58f04ecac
-- title:
--   Gelf M: is Unit det
-- statement:
--   The Gelf M construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L139-L142

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
import Theorems.hex_bc.hex_cb.Thm_GlobalTheory_FockBasisMatrix_isUnit_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
open PowerSeries
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.isUnit_det (A : Matrix (Fin n) (Fin n) ℂ) : IsUnit (M A).det := by sorry
