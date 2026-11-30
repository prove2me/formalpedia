-- Prove2me | Theorems.hex_e8.hex_0d.Thm_GlobalTheory_CompanionTheory_TensEigSecond_contr_add
-- name    : GlobalTheory.CompanionTheory.TensEigSecond.contr_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:06.737136+00:00
-- url     : https://prove2.me/theorems/e80dd8a9-7078-5a0f-a85a-10677222db83
-- title:
--   Tens Eig Second: contr add
-- statement:
--   The Tens Eig Second construction uses the contr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L21-L22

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

theorem GlobalTheory.CompanionTheory.TensEigSecond.contr_add (v w : V ⊗[ℂ] W) (l : Module.Dual ℂ V) : contr (v + w) l = contr v l + contr w l := by sorry
