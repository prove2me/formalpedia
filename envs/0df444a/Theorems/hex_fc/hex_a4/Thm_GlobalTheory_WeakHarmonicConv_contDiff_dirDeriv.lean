-- Prove2me | Theorems.hex_fc.hex_a4.Thm_GlobalTheory_WeakHarmonicConv_contDiff_dirDeriv
-- name    : GlobalTheory.WeakHarmonicConv.contDiff_dirDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:28:39.099146+00:00
-- url     : https://prove2.me/theorems/fca407cd-2995-52ef-ae9e-481e4a7ba26d
-- title:
--   Weak Harmonic Conv: cont Diff dir Deriv
-- statement:
--   The Weak Harmonic Conv construction uses the cont Diff dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L8-L10

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.WeakHarmonicConv

theorem GlobalTheory.WeakHarmonicConv.contDiff_dirDeriv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) := by sorry
