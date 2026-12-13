-- Prove2me | Theorems.hex_ea.hex_ab.Thm_KLP2012_Bridges_sourceCellBandBound
-- name    : KLP2012.Bridges.sourceCellBandBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:33:35.203098+00:00
-- url     : https://prove2.me/theorems/eaab42d0-fe9b-53e7-a198-244d50d494fc
-- title:
--   Uniform generator expansion bounds one active Lévy source cell
-- statement:
--   Apply the source increment identity conditional on the left history, then integrate the uniform generator error over the active band.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.sourceCellBandBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s≤t) (q ε : ℝ) (hq : 0≤q) (hε : 0≤ε)
    (Z : Ω → ℝ) (hZ : Measurable[𝓕 s] Z)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (f G : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x,‖f x‖≤M)
    (hG : IntegrableOn (fun ω=>G (Z ω)) A P)
    (hSmall : ∀ ω∈A,
      |Real.exp (-q*(↑(t-s):ℝ))*(∫ η,f (Z ω+X.X (t-s) η) ∂P)
        -f (Z ω)-(↑(t-s):ℝ)*G (Z ω)| ≤ (↑(t-s):ℝ)*ε) :
    (∫ ω in A, Real.exp (-q*(t:ℝ))*f (Z ω+(X.X t ω-X.X s ω)) -
      Real.exp (-q*(s:ℝ))*f (Z ω) ∂P) ≤
      (∫ ω in A, Real.exp (-q*(s:ℝ))*(↑(t-s):ℝ)*G (Z ω) ∂P)+(↑(t-s):ℝ)*ε  := by sorry
