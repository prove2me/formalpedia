-- Prove2me | Theorems.hex_e7.hex_ae.Thm_UnitaryProducts_Corrector_analyticOnNhd_tsum_coeff
-- name    : UnitaryProducts.Corrector.analyticOnNhd_tsum_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:18:00.194381+00:00
-- url     : https://prove2.me/theorems/e7aefc7e-23ea-57e0-9d57-8859f1db6007
-- title:
--   Corrector: analytic On Nhd tsum coeff
-- statement:
--   **A scalar power series is analytic on its disc of convergence.**  If `∑ |c n| rⁿ` converges
--   for every `0 ≤ r < R`, then `a ↦ ∑ c n aⁿ` is analytic on the ball of radius `R`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerSeries.lean#L34-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerSeries.lean#L34-L50

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.analyticOnNhd_tsum_coeff {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n)) :
    AnalyticOnNhd ℂ (fun a : A ↦ ∑' n : ℕ, c n • a ^ n) (Metric.ball 0 R) := by sorry
