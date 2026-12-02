-- Prove2me | Theorems.hex_fe.hex_f4.Thm_UnitaryProducts_norm_evol_duhamel_two_le
-- name    : UnitaryProducts.norm_evol_duhamel_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:17:57.037918+00:00
-- url     : https://prove2.me/theorems/fef429e6-caa2-56ae-ace6-4fc61bd4f0bc
-- title:
--   Unitary Products: norm evol duhamel two le
-- statement:
--   **The second-order Duhamel expansion.**  If `e^{-ivA}` and `e^{-ivB}` stay within `Q` of each
--   other on `[0, 1]` and `B` is Hermitian, then
--   `‖e^{-iA} - e^{-iB} + i e^{-iB} Φ_B(A - B)‖ ≤ Q ‖A - B‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L101-L131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L101-L131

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

theorem UnitaryProducts.norm_evol_duhamel_two_le [NeZero d] {A B : 𝕄} {Q : ℝ} (hB : B.IsHermitian)
    (hQ : ∀ v ∈ Icc (0 : ℝ) 1, ‖evol A v - evol B v‖ ≤ Q) :
    ‖evol A 1 - evol B 1 + I • (evol B 1 * phiSeries (I • adL B) (A - B))‖ ≤ Q * ‖A - B‖ := by sorry
