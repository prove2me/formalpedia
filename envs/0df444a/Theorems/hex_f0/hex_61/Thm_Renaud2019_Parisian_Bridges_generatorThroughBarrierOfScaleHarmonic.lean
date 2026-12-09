-- Prove2me | Theorems.hex_f0.hex_61.Thm_Renaud2019_Parisian_Bridges_generatorThroughBarrierOfScaleHarmonic
-- name    : Renaud2019.Parisian.Bridges.generatorThroughBarrierOfScaleHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:01.468418+00:00
-- url     : https://prove2.me/theorems/f0611ad8-d1a1-5e27-abce-a61831e37833
-- title:
--   Scale harmonicity transfers through the barrier
-- statement:
--   All negative jumps land in the scale branch; at the barrier use the matching derivatives.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.generatorThroughBarrierOfScaleHarmonic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b x : ℝ) (hx : 0 < x) (hxb : x ≤ b)
    (hjets : x = b →
      deriv (barrierProfile L p q W b) x =
        deriv (fun y => parisianScale L p q W y / parisianDeriv L p q W b) x ∧
      iteratedDeriv 2 (barrierProfile L p q W b) x =
        iteratedDeriv 2 (fun y => parisianScale L p q W y / parisianDeriv L p q W b) x)
    (hZ : L.generator (parisianScale L p q W) x = q*parisianScale L p q W x) :
    killedGenerator L p q (barrierProfile L p q W b) x = 0 := by sorry
