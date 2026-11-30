-- Prove2me | Theorems.hex_f9.hex_1f.Thm_quantitative_analytic
-- name    : quantitative_analytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:45:52.076437+00:00
-- url     : https://prove2.me/theorems/f91fd91c-9e56-5ca7-8a07-521e8059ccf1
-- title:
--   quantitative analytic: quantitative analytic
-- statement:
--   Let `F` be holomorphic and injective on a neighbourhood
--   of the closed unit disk, `Ω₁ = F(𝔻)`, `k > 0` and `m ≥ 1` with `λ_m(Ω₁) ≤ k²`
--   (equivalently `m ≤ N_{Ω₁}(k²)`). Then
--   `k² |Ω₁| ≥ 4πm + 2 ∫₀¹ τ_m(L_{r,k}) dr` and the tail integral is positive.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3366-L3393
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3366-L3393

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric

theorem quantitative_analytic (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : 1 ≤ m)
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ENNReal.ofReal (4 * π * m) + 2 * ∫⁻ r in Ico 0 1, spectralTail m (holL F k r) ≤
        ENNReal.ofReal (k ^ 2) * volume (F '' ball 0 1) ∧
      0 < ∫⁻ r in Ico 0 1, spectralTail m (holL F k r) := by sorry
