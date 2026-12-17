-- Prove2me | Theorems.hex_e1.hex_cf.Thm_GlobalTheory_DoublingFrame_differentiableOn_transl
-- name    : GlobalTheory.DoublingFrame.differentiableOn_transl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:46:43.652976+00:00
-- url     : https://prove2.me/theorems/e1cf95b2-61f1-59af-8691-fc05159d0228
-- title:
--   Doubling Frame: differentiable On transl
-- statement:
--   The Doubling Frame construction uses the differentiable On transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L199-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L199-L207

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_c9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemannStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_6c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormFderivLeOfClosedBallSubset
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRiemannFramedCharts
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat IsMetric cov IsFactor IsPeriodMap transl per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.DoublingFrame

theorem GlobalTheory.DoublingFrame.differentiableOn_transl {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap U τ) (x : Fl g) :
    DifferentiableOn ℂ (transl τ x) (cov U g) := by sorry
