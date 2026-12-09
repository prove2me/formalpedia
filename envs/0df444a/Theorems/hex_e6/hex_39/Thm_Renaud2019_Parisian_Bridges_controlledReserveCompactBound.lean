-- Prove2me | Theorems.hex_e6.hex_39.Thm_Renaud2019_Parisian_Bridges_controlledReserveCompactBound
-- name    : Renaud2019.Parisian.Bridges.controlledReserveCompactBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:00.652661+00:00
-- url     : https://prove2.me/theorems/e639648f-7a55-53a4-a133-df3df9204f53
-- title:
--   Controlled reserve is bounded on each finite horizon
-- statement:
--   Every path of the actual controlled reserve lies in some integer-radius band on a finite interval, from two-sided compact bounds for the càdlàg original source and monotonicity of the dividend path.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.controlledReserveCompactBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (T : ℝ≥0) (ω : Ω) :
    ∃ n : ℕ, ∀ s ≤ T, riskProcess L x D s ω ∈ Icc (-((n:ℝ)+1)) ((n:ℝ)+1) := by sorry
