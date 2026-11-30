-- Prove2me | Theorems.hex_ec.hex_03.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_taylor
-- name    : GlobalTheory.CompanionTheory.WaveCurve.wv_taylor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:29.47566+00:00
-- url     : https://prove2.me/theorems/ec039e4b-5f81-5eaf-b080-6ec5cff8f24b
-- title:
--   Wave Curve: wv taylor
-- statement:
--   The Wave Curve construction uses the wv taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L216-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L216-L265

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

theorem GlobalTheory.CompanionTheory.WaveCurve.wv_taylor (c : ℝ) {N j : ℕ} (hj : j + 2 ≤ 4 * N) (t h y : ℝ) (hh : |h| ≤ 1) :
    ‖wv c N j (t + h) y - wv c N j t y - (h : ℂ) * wv c N (j + 1) t y‖ ≤
      Real.exp ((|t| + 1) * Real.sqrt (max (c + 1) 0)) * h ^ 2 := by sorry
