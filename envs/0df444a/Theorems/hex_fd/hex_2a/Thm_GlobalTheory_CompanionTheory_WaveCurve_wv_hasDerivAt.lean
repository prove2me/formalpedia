-- Prove2me | Theorems.hex_fd.hex_2a.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_hasDerivAt
-- name    : GlobalTheory.CompanionTheory.WaveCurve.wv_hasDerivAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:17.889236+00:00
-- url     : https://prove2.me/theorems/fd2a12c2-29fd-5845-a619-7f20c779b9e7
-- title:
--   Wave Curve: wv has Deriv At
-- statement:
--   The Wave Curve construction uses the wv has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L212-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L212-L214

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

theorem GlobalTheory.CompanionTheory.WaveCurve.wv_hasDerivAt (c : ℝ) (N j : ℕ) (t y : ℝ) :
    HasDerivAt (fun τ : ℝ => wv c N j τ y) (wv c N (j + 1) t y) t := by sorry
