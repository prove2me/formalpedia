-- Prove2me | Theorems.hex_e9.hex_f0.Thm_helmholtz_runge_entire
-- name    : helmholtz_runge_entire
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:01.256131+00:00
-- url     : https://prove2.me/theorems/e9f051a6-dd63-5e92-a963-619c75b065c0
-- title:
--   helmholtz runge entire: helmholtz runge entire
-- statement:
--   **Runge approximation for the Helmholtz equation.** A solution of `Δφ + k²φ = 0` on
--   `Ω_{r_*} = F(r_*𝔻)` is approximated, with its first derivatives, uniformly on `F(r𝔻̄)`
--   (`r < r_*`) by solutions of the Helmholtz equation on the whole plane.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1966-L1973
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1966-L1973

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmholtz_runge_entire (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∀ z ∈ F '' closedBall 0 r,
      ‖ψ z - φ z‖ < ε ∧ ‖fderiv ℝ ψ z - fderiv ℝ φ z‖ < ε := by sorry
