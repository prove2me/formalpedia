-- Prove2me | Theorems.hex_fb.hex_d6.Thm_Kyprianou_Ch07_finiteDensityFactorProductIdentifiesConvolutionV1
-- name    : Kyprianou.Ch07.finiteDensityFactorProductIdentifiesConvolutionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:57:51.527485+00:00
-- url     : https://prove2.me/theorems/fbd6e404-2726-5346-b33d-eddf46b9068e
-- title:
--   Characteristic factor product identifies finite convolution density
-- statement:
--   If three nonnegative integrable densities have the stated characteristic-factor product for nonzero arguments, the third density agrees almost everywhere with the convolution of the first two plus the nonnegative scalar multiple of the first. This includes the atom contribution to the second factor.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.finiteDensityFactorProductIdentifiesConvolutionV1 (F G H : ℝ → ENNReal)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hFF : (∫⁻ x, F x ∂volume) < ⊤)
    (hGF : (∫⁻ x, G x ∂volume) < ⊤)
    (hHF : (∫⁻ x, H x ∂volume) < ⊤)
    (e : NNReal)
    (hFactor : ∀ θ : ℝ, θ ≠ 0 →
      charFun (volume.withDensity H) θ =
        charFun (volume.withDensity F) θ *
          (((e:ℝ):ℂ) + charFun (volume.withDensity G) θ)) :
    H =ᵐ[volume] (fun x => (e:ENNReal)*F x + lconvolution F G volume x) := by sorry
