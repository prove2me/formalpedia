-- Prove2me | Theorems.hex_fa.hex_a4.Thm_RefractedLevy2010_Bridges_spectrallyNegativeNaturalDriver
-- name    : RefractedLevy2010.Bridges.spectrallyNegativeNaturalDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:19.443087+00:00
-- url     : https://prove2.me/theorems/faa4244c-fc5b-58a5-bd4f-44a79ba073cb
-- title:
--   Package a true nonpositive-jump Lévy law as a spectrally negative natural-filtration model
-- statement:
--   Package a true nonpositive-jump Lévy law as a spectrally negative natural-filtration model.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.spectrallyNegativeNaturalDriver {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hm : ∀ t,Measurable (X t))
    (hNeg : ∀ᵐ ω ∂P,∀ t l,0 < t →
      Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l) → X t ω≤l)
    (c σ : ℝ) (ν : Measure ℝ) (hσ : 0≤σ) (hν : ν (Ici 0)=0)
    (hνi : (∫⁻ z,ENNReal.ofReal (min 1 (z^2)) ∂ν)<⊤)
    (hL : ∀ t θ,0≤θ → Integrable (fun ω => Real.exp (θ*X t ω)) P ∧
      (∫ ω,Real.exp (θ*X t ω) ∂P)=Real.exp ((t:ℝ)*laplaceExponent c σ ν θ)) :
    ∃ (𝓕 : Filtration ℝ≥0 mΩ) (Y : SpectrallyNegativeLevy P 𝓕),
      Y.c=c ∧ Y.σ=σ ∧ Y.ν=ν ∧ ∀ᵐ ω ∂P, ∀ t,Y.X t ω=X t ω  := by sorry
