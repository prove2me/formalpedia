-- Prove2me | Theorems.hex_ec.hex_54.Thm_Noba2021_Bridges_classicalCoreMarkedKilledIntegral
-- name    : Noba2021.Bridges.classicalCoreMarkedKilledIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:49:50.790485+00:00
-- url     : https://prove2.me/theorems/ec546fe4-4fed-5bf2-8edf-9e7a43bbfe6f
-- title:
--   Marked tail equals the completed classical killed resolvent
-- statement:
--   Use the exact original path completion and weighted killed resolvent for the first-mark renewal.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreMarkedKilledIntegral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : SpectrallyNegativeLevy P.completion F) [IsProbabilityMeasure P.completion]
    (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a q x : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hc : Continuous W)
    (Q : Measure ℝ) (hQ : IsIntervalKilledResolvent P.completion (shifted N.X x) q a Q)
    (hDen : Q=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK : ∀ y∈Ioo 0 a,0 ≤ killedIntervalDensity W a x y)
    (U D : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (E : (ℝ≥0 → ℝ)×ℝ≥0 → ℝ) (hEm : Measurable E)
    (hE : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) → ∀ t,E (y,t)=y t)
    (hYm : Measurable Y) (hU : Measurable U) (hD : Measurable D)
    (p : ℝ → ℝ) (hp : Measurable p) (hb : ∀ y,p y∈Icc (0:ℝ) 1) :
    let S (w : Ω) : Set ℝ := {t | (t.toNNReal:WithTop ℝ≥0) < min (U w) (D w)}
    (∫ w, ∫ t in Ici (0:ℝ)∩S w,
      Real.exp (-q*t)*(∫ z,p (x+E (Y w,t.toNNReal)+z) ∂μ) ∂volume ∂P) =
    ∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y*(∫ z,p (y+z) ∂μ) ∂volume := by sorry
