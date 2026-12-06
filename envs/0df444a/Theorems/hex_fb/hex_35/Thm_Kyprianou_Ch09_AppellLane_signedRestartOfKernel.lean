-- Prove2me | Theorems.hex_fb.hex_35.Thm_Kyprianou_Ch09_AppellLane_signedRestartOfKernel
-- name    : Kyprianou.Ch09.AppellLane.signedRestartOfKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:49.194044+00:00
-- url     : https://prove2.me/theorems/fb35b5d0-faa0-568d-8ea1-1c42cf71783a
-- title:
--   Signed integrals from a weighted nonnegative test law
-- statement:
--   Let $d\ge0$ be a measurable weight, finite almost everywhere for a sigma-finite measure $\mu$; let $\nu$ be sigma-finite. Suppose $a$ is a real-valued integrable test under $\rho$, $G$ is a measurable real-valued function on the product space, and for every measurable nonnegative function $\varphi$ the integrals of $\varphi(a)$ under $\rho$ and $d(u)\varphi(G(u,v))$ under $\mu\otimes\nu$ agree. Then $$\int a\,d\rho=\int d(u)\left(\int G(u,v)\,\nu(dv)\right)\mu(du).$$ This allows an integrable signed payoff with no boundedness premise.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9 (supporting lemma).

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal

/-- An identity of weighted nonnegative-test integrals gives the corresponding
signed integral identity whenever the left-hand payoff is integrable. -/

theorem Kyprianou.Ch09.AppellLane.signedRestartOfKernel {J A E : Type*} [MeasurableSpace J] [MeasurableSpace A] [MeasurableSpace E]
    (ρ : Measure J) (μ : Measure A) [SFinite μ] (ν : Measure E) [SFinite ν]
    (d : A → ℝ≥0∞) (hd : Measurable d) (hdf : ∀ᵐ u ∂μ, d u < ⊤)
    (a : J → ℝ) (ha : Integrable a ρ)
    (G : A × E → ℝ) (hG : Measurable G)
    (hK : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      (∫⁻ w, φ (a w) ∂ρ) =
        ∫⁻ u, d u * (∫⁻ v, φ (G (u,v)) ∂ν) ∂μ) :
    (∫ w, a w ∂ρ) = ∫ u, (d u).toReal * (∫ v, G (u,v) ∂ν) ∂μ := by sorry
