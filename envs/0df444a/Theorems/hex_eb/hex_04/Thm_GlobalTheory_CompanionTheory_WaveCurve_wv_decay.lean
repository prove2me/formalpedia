-- Prove2me | Theorems.hex_eb.hex_04.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_decay
-- name    : GlobalTheory.CompanionTheory.WaveCurve.wv_decay
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:29.463127+00:00
-- url     : https://prove2.me/theorems/eb041e36-b723-5b82-8f2f-28da0c56c7f7
-- title:
--   Wave Curve: wv decay
-- statement:
--   The Wave Curve construction uses the wv decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L146-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L146-L158

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))

theorem GlobalTheory.CompanionTheory.WaveCurve.wv_decay (c : ℝ) {N j : ℕ} (hj : j + 1 ≤ 4 * N) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ 2 * Real.exp (|t| * Real.sqrt (max (c + 1) 0)) * (1 + Real.sqrt |y|)⁻¹ := by sorry
