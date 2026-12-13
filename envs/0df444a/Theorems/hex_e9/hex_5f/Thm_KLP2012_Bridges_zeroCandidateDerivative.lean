-- Prove2me | Theorems.hex_e9.hex_5f.Thm_KLP2012_Bridges_zeroCandidateDerivative
-- name    : KLP2012.Bridges.zeroCandidateDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:06:13.023975+00:00
-- url     : https://prove2.me/theorems/e95fdbe8-5cf9-5634-84d4-0c652f189b02
-- title:
--   With zero as the fitted threshold, the payout slope is at most one
-- statement:
--   Use the decreasing spectral mixture and the exact right-origin limit of the shifted scale derivative. The zero-threshold criterion gives the bound in both the Gaussian and finite-activity cases and excludes infinite activity without a Gaussian term.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open Kyprianou.Ch08

theorem KLP2012.Bridges.zeroCandidateDerivative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (hb : IsGreatest (bMinimizers Wtilde W q δ φ) 0) :
    ∀ x>0,deriv (refractionValue Wtilde W q δ φ 0) x≤1  := by sorry
