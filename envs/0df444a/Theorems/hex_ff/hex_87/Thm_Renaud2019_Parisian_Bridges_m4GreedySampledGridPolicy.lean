-- Prove2me | Theorems.hex_ff.hex_87.Thm_Renaud2019_Parisian_Bridges_m4GreedySampledGridPolicy
-- name    : Renaud2019.Parisian.Bridges.m4GreedySampledGridPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:13:27.041016+00:00
-- url     : https://prove2.me/theorems/ff873699-50be-523b-aee4-b291a8050890
-- title:
--   Greedy sampled grid policy
-- statement:
--   A greedy deferred cumulative request sampled on any finite prefix of an ordered stopping grid gives an actual Parisian dividend policy. The request is allowed to depend on all information at the stopping nodes.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_99.hex_85.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridPayments
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A greedy deferred cumulative request sampled on any finite prefix of
an ordered stopping grid gives an actual Parisian dividend policy. The
request is allowed to depend on all information at the stopping nodes. -/

theorem Renaud2019.Parisian.Bridges.m4GreedySampledGridPolicy {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (g : ℕ → Ω → ℝ≥0) (hG : ∀ k, IsStoppingTime 𝓕 (fun ω => (g k ω : WithTop ℝ≥0)))
    (hg : ∀ ω, StrictMono (fun k => g k ω))
    (A : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 A)
    (hMon : ∀ ω, Monotone (fun u => A u ω)) (h0 : ∀ ω, 0 ≤ A 0 ω)
    (hArc : ∀ ω t, ContinuousWithinAt (fun u => A u ω) (Ici t) t)
    (N : ℕ) :
    let a (k : ℕ) (ω : Ω) := A (g k ω) ω
    let r (k : ℕ) (ω : Ω) := x+L.X (g k ω) ω
    let B (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (a 0 ω) (r 0 ω)))
      (fun k b => max b (min (a (k+1) ω) (r (k+1) ω)))
    let d (k : ℕ) (ω : Ω) := B ω k-(if k = 0 then 0 else B ω (k-1))
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin N, if g j ω < t then d j ω else 0
    IsParisianPolicy L x D ∧
    (∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin N => ENNReal.ofReal (d i ω) • Measure.dirac (g i ω:ℝ))) ∧
    (∀ i, Measurable[(hG i).measurableSpace] (d i)) ∧
    (∀ t ω, (∑ j : Fin N, if g j ω = t then d j ω else 0) ≤
      max 0 (x+L.X t ω-(∑ j : Fin N, if g j ω < t then d j ω else 0))) := by sorry
