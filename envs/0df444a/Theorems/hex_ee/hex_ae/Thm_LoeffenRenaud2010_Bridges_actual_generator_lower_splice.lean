-- Prove2me | Theorems.hex_ee.hex_ae.Thm_LoeffenRenaud2010_Bridges_actual_generator_lower_splice
-- name    : LoeffenRenaud2010.Bridges.actual_generator_lower_splice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:01:25.219158+00:00
-- url     : https://prove2.me/theorems/eeae38d6-e109-59cc-bcbf-421be8b2964f
-- title:
--   Lowering only deep negative values cannot increase the candidate generator
-- statement:
--   The active value and derivatives are unchanged; compensate the integrable far-tail difference and compare the two jump residuals.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_lower_splice {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (S K δ x : ℝ) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hf : Measurable f) (ht : X.ν (Iic (-δ)) < ⊤)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-δ)) X.ν)
    (hE : ∀ t ≥ -δ, f t=w t)
    (hLow : ∀ t, S+K*t ≤ f t) (hUp : ∀ t, f t ≤ w t)
    (hW : X.GeneratorIntegrable w x) :
    f x=w x ∧ deriv f x=deriv w x ∧ X.GeneratorIntegrable f x ∧ X.generator f x ≤ X.generator w x := by
  sorry
