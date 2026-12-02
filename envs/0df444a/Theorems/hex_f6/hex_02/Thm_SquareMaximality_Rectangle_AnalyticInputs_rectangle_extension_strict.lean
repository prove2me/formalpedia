-- Prove2me | Theorems.hex_f6.hex_02.Thm_SquareMaximality_Rectangle_AnalyticInputs_rectangle_extension_strict
-- name    : SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:31.32465+00:00
-- url     : https://prove2.me/theorems/f602a0ee-b312-5dd3-abcd-e33a0d2c971a
-- title:
--   Analytic Inputs: rectangle extension strict
-- statement:
--   Strict version of equation `rectangle-extension` for `r < s`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L276-L289
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L276-L289

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_strict (h : AnalyticInputs κ) {r s : ℕ}
    (hr : 0 < r) (hrs : r < s) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect r r : ℝ) <
      κ * (r : ℝ) * ((s - r : ℕ) : ℝ) := by sorry
