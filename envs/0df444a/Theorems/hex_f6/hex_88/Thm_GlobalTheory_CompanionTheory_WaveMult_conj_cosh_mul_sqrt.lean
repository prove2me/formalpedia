-- Prove2me | Theorems.hex_f6.hex_88.Thm_GlobalTheory_CompanionTheory_WaveMult_conj_cosh_mul_sqrt
-- name    : GlobalTheory.CompanionTheory.WaveMult.conj_cosh_mul_sqrt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:07:48.353257+00:00
-- url     : https://prove2.me/theorems/f6881c4e-7100-538e-bab5-2773c47d3931
-- title:
--   Wave Mult: conj cosh mul sqrt
-- statement:
--   The Wave Mult construction uses the conj cosh mul sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformCasimirReal.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformCasimirReal.lean#L91-L101

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondGelfandInvariantValueEq
import Definitions.hex_eb.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformCasimirReal
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult

theorem GlobalTheory.CompanionTheory.WaveMult.conj_cosh_mul_sqrt {c : ℂ} (hc : conj c = c) (t : ℝ) :
    conj (Complex.cosh (t * c ^ (1 / 2 : ℂ))) = Complex.cosh (t * c ^ (1 / 2 : ℂ)) := by sorry
