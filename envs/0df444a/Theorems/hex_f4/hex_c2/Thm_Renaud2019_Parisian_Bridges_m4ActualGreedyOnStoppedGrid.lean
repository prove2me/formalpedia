-- Prove2me | Theorems.hex_f4.hex_c2.Thm_Renaud2019_Parisian_Bridges_m4ActualGreedyOnStoppedGrid
-- name    : Renaud2019.Parisian.Bridges.m4ActualGreedyOnStoppedGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:44.816013+00:00
-- url     : https://prove2.me/theorems/f4c2bd99-190a-587c-861e-3f5a55fade01
-- title:
--   Actual greedy on stopped grid
-- statement:
--   An arbitrary admissible dividend strategy can be deferred to any finite increasing stopping grid on an event known at the nodes. Its genuine paid-level clock equals the finite-grid cumulative crossing.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_ff.hex_87.Thm_Renaud2019_Parisian_Bridges_m4GreedySampledGridPolicy
import Theorems.hex_0d.hex_e1.Thm_Renaud2019_Parisian_Bridges_m4MaskStoppedGridPayments
import Theorems.hex_1c.hex_b8.Thm_Renaud2019_Parisian_Bridges_m4OrderedGridRunningCashBound
import Theorems.hex_80.hex_09.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridPaidLevelClock
import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false

/-- An arbitrary admissible dividend strategy can be deferred to any
finite increasing stopping grid on an event known at the nodes. Its
genuine paid-level clock equals the finite-grid cumulative crossing. -/

theorem Renaud2019.Parisian.Bridges.m4ActualGreedyOnStoppedGrid {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D)
    (g : ℕ → Ω → ℝ≥0) (hG : ∀ k, IsStoppingTime 𝓕 (fun ω => (g k ω : WithTop ℝ≥0)))
    (hg : ∀ ω, StrictMono (fun k => g k ω))
    (N : ℕ) (E : Set Ω) (hE : ∀ i, MeasurableSet[(hG i).measurableSpace] E) :
    let A := rightLimit D
    let R (t : ℝ≥0) (ω : Ω) := x+L.X t ω
    let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (A (g 0 ω) ω) (R (g 0 ω) ω)))
      (fun k a => max a (min (A (g (k+1) ω) ω) (R (g (k+1) ω) ω)))
    let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
    let S (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then E.indicator (d i) ω else 0
    IsParisianPolicy L x S ∧ (∀ t ω, S t ω ≤ D t ω) ∧
    (∀ ω y, 0 ≤ y →
        (⨅ (t : ℝ≥0) (_ : y < rightLimit S t ω), (t:ℝ≥0∞)) =
          if ω ∈ E then (⨅ (k : ℕ) (_ : k < N ∧ y < B ω k), (g k ω:ℝ≥0∞)) else ⊤) ∧
    (∀ i : Fin N, Measurable[(hG i).measurableSpace] (E.indicator (d i))) ∧
    ∀ i : Fin N, ∀ ω, 0 ≤ E.indicator (d i) ω := by sorry
