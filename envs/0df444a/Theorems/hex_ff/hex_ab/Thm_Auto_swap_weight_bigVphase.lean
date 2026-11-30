-- Prove2me | Theorems.hex_ff.hex_ab.Thm_Auto_swap_weight_bigVphase
-- name    : Auto.swap_weight_bigVphase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:14:50.071574+00:00
-- url     : https://prove2.me/theorems/ffab7a2e-1b24-5724-974e-0bbaf2e49e4a
-- title:
--   Auto: swap weight big Vphase
-- statement:
--   **Interchange**: a weight paired against `V(θ)` through a continuous kernel.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2978-L3069
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2978-L3069

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.swap_weight_bigVphase {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (W : α → ℂ) (Kf : ℝ → ℂ) (hKf : Continuous Kf)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) :
    (∫ x, W x * (∫ θ in (0:ℝ)..1, Kf θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))) ∂μ)
      = ∫ θ in (0:ℝ)..1, Kf θ * ∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ := by sorry
