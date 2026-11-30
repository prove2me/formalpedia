-- Prove2me | Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_WaveCurve_chj_hasDerivAt
-- name    : GlobalTheory.CompanionTheory.WaveCurve.chj_hasDerivAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:49.595243+00:00
-- url     : https://prove2.me/theorems/eec92880-e998-5ccd-a5ef-346019588944
-- title:
--   Wave Curve: chj has Deriv At
-- statement:
--   The Wave Curve construction uses the chj has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L182-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L182-L210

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

theorem GlobalTheory.CompanionTheory.WaveCurve.chj_hasDerivAt (j : ℕ) (t y : ℝ) :
    HasDerivAt (fun τ : ℝ => chj j τ y) (chj (j + 1) t y) t := by sorry
