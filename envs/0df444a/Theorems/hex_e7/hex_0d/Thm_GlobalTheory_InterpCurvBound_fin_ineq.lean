-- Prove2me | Theorems.hex_e7.hex_0d.Thm_GlobalTheory_InterpCurvBound_fin_ineq
-- name    : GlobalTheory.InterpCurvBound.fin_ineq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:42.845133+00:00
-- url     : https://prove2.me/theorems/e70d3d61-4916-4786-a351-cadbc134caa4
-- title:
--   Interp Curv Bound: fin ineq
-- statement:
--   The Interp Curv Bound construction uses the fin ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricCurvatureBound.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricCurvatureBound.lean#L17-L38

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomyStatement
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurvBound

theorem GlobalTheory.InterpCurvBound.fin_ineq {x y w : ℂ} {σ a b c₀ c₃ k M : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hx : ‖x‖ ≤ c₀ * M * a) (hy : ‖y‖ ≤ c₃ * M * b)
    (hw : |w.re| ≤ k * M * ((1 - σ) * a + σ * b)) :
    |((((1 - σ : ℝ) : ℂ) * x + (σ : ℂ) * y + w).re)| ≤ (|c₀| + |c₃| + k) * M * ((1 - σ) * a + σ * b) := by sorry
