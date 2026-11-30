-- Prove2me | Theorems.hex_ee.hex_2e.Thm_GlobalTheory_CompanionTheory_WaveMult_conv_eq_of_isKer
-- name    : GlobalTheory.CompanionTheory.WaveMult.conv_eq_of_isKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:24.189973+00:00
-- url     : https://prove2.me/theorems/ee2e2f8d-f85b-586d-99d2-c5af6a41dafa
-- title:
--   Wave Mult: conv eq of is Ker
-- statement:
--   The Wave Mult construction uses the conv eq of is Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelConvolution.lean#L58-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelConvolution.lean#L58-L98

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8b.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelCompositionStatement
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_cc.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralConvApplyEq
import Definitions.hex_f6.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KRegConv
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvRightEquivariant
import Definitions.hex_e3.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolution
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

theorem GlobalTheory.CompanionTheory.WaveMult.conv_eq_of_isKer : LgFacts → Unimod → RCalc → WaveSpeed → WaveEx → KerUniq → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (w w' : List (Bool × ℕ)) (g g' : ℝ → ℝ) (T T' : ℝ) (k k' K : Mat n → (E.V →L[ℂ] E.V)), IsBump g T → IsBump g' T' → IsKer μ E w g k → IsKer μ E w' g' k' → IsKer μ E (w ++ w') (gconv g g') K → ∀ y ∈ GLs n, conv μ E k k' y = K y := by sorry
