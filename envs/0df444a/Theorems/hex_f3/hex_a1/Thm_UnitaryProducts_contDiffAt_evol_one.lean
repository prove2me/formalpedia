-- Prove2me | Theorems.hex_f3.hex_a1.Thm_UnitaryProducts_contDiffAt_evol_one
-- name    : UnitaryProducts.contDiffAt_evol_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:18:26.378419+00:00
-- url     : https://prove2.me/theorems/f3a12a05-5972-50f9-a351-49cc108264c4
-- title:
--   Unitary Products: cont Diff At evol one
-- statement:
--   `X ↦ e^{-iX}` is analytic, hence smooth.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L173-L182
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L173-L182

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.contDiffAt_evol_one (X₀ : 𝕄) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun X : 𝕄 ↦ evol X 1) X₀ := by sorry
