-- Prove2me | Theorems.hex_e3.hex_2b.Thm_RefractedLevy2010_Bridges_negativePoissonCompensatedBandExact
-- name    : RefractedLevy2010.Bridges.negativePoissonCompensatedBandExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:49.827929+00:00
-- url     : https://prove2.me/theorems/e32b0db3-571a-567d-b5d2-dbc49ebbe505
-- title:
--   Compensated small-jump band with exact raw path readback
-- statement:
--   Compensated small-jump band with exact raw path readback.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale

open MeasureTheory ProbabilityTheory Filter Set RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.negativePoissonCompensatedBandExact {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hB' : B ⊆ Ioo (-1:ℝ) 0) (hfin : ν B < ⊤) :
    let m := (volume : Measure ℝ).prod ν
    let F (t : ℝ≥0) := (Ioc (0:ℝ) (t:ℝ) ×ˢ B).indicator (fun z : ℝ × ℝ => z.2)
    ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ t,StronglyMeasurable[prmFiltration K J ν hd.measurable_count hd.measurable_point t] (M t)) ∧
      (∀ t, ∃ hf : MemLp (F t) 2 m, M t =ᵐ[P] compensatedPoissonIntegral hd (hf.toLp (F t))) ∧
      (∀ t ω,M t ω = -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
        - (t:ℝ)*(∫ y in B,y ∂ν)) ∧
      (∀ᵐ ω ∂P,∀ t,ContinuousWithinAt (fun s => M s ω) (Ici t) t)  := by sorry
