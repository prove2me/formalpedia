-- Prove2me | Theorems.hex_e1.hex_70.Thm_KLP2012_Bridges_tiltedMomentStrictVariance
-- name    : KLP2012.Bridges.tiltedMomentStrictVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:24:30.695241+00:00
-- url     : https://prove2.me/theorems/e170f6d0-dc29-5961-ab1b-1161aea029a9
-- title:
--   Strict positive weighted variance bound for the positive Laplace mixing measure
-- statement:
--   Strict positive weighted variance bound for the positive Laplace mixing measure.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.tiltedMomentStrictVariance (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : 0<μ (Ioi 0))
    (p x : ℝ) (hp : 0<p) (hx : 0<x) :
    let M (n : ℕ) := ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t) ∂μ
    0 < M 1 ∧ (M 2)^2≤M 1*M 3 ∧ 0<p^2*M 1+2*p*M 2+M 3  := by sorry
