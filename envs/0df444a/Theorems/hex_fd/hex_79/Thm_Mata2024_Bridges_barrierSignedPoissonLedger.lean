-- Prove2me | Theorems.hex_fd.hex_79.Thm_Mata2024_Bridges_barrierSignedPoissonLedger
-- name    : Mata2024.Bridges.barrierSignedPoissonLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:03:02.925627+00:00
-- url     : https://prove2.me/theorems/fd799750-06ad-5dc0-adab-c393fe238826
-- title:
--   BarrierSignedPoissonLedger
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Mata2024.Bridges.barrierSignedPoissonLedger {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q r β a b : ℝ) (hq : 0<q) (hr : 0<r) (hβ : 1<β)
    (ha : 0≤a) (hab : a≤b) (hEl : Eligible M b) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β)
    (f d e g : ℝ→ℝ) (hd : Measurable d) (hs : Slopes f β)
    (h₁ : Cline1 f d) (h₂ : ¬BV M → Cline2 f d e)
    (hAff : ∀ z≥a,f z=f a+(z-a)) (hLower : ∀ z≤0,f z=f 0+β*z)
    (hSlope : downRegular M → Tendsto (fun t => (f t-f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 β))
    (hgm : Measurable g)
    (hGen : ∀ x>0,g x=generator M f d e x-(q+r)*f x+r*w x)
    (hRight : ∀ x≥0, ContinuousWithinAt g (Ici x) x)
    (hBnd : ∀ B≥0, ∃ C≥0,∀ x∈Icc (0:ℝ) B, |g x|≤C) :
    ∃ Y : Ω×ℝ→ℝ, Measurable Y ∧
      (∀ᵐ ω ∂P,Y (ω,0)=b ∧ (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧
        ContinuousWithinAt (fun t => Y (ω,t)) (Ici (0:ℝ)) 0) ∧
      barrierValue M q r β b b w-f b =
        ∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-(q+r)*t)*g (Y (ω,t)) ∂volume ∂P := by sorry
