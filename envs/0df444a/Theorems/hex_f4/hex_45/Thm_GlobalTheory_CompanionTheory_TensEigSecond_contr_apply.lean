-- Prove2me | Theorems.hex_f4.hex_45.Thm_GlobalTheory_CompanionTheory_TensEigSecond_contr_apply
-- name    : GlobalTheory.CompanionTheory.TensEigSecond.contr_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:55.962004+00:00
-- url     : https://prove2.me/theorems/f4456233-5a7a-5eba-9596-f87c2e2e09d8
-- title:
--   Tens Eig Second: contr apply
-- statement:
--   The Tens Eig Second construction uses the contr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L15-L16

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_32.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensEigSecond
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensEigSecond.contr_apply (v : V ⊗[ℂ] W) (l : Module.Dual ℂ V) :
    contr v l = TensorProduct.lid ℂ W (LinearMap.rTensor W l v) := by sorry
