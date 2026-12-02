-- Prove2me | Theorems.hex_fb.hex_d1.Thm_UnitaryProducts_norm_specProj_sub_le_widened_residual
-- name    : UnitaryProducts.norm_specProj_sub_le_widened_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:43.706391+00:00
-- url     : https://prove2.me/theorems/fbd1fd29-ba09-5d5c-8f9f-040c2fa0fcd1
-- title:
--   Unitary Products: norm spec Proj sub le widened residual
-- statement:
--   **Davis–Kahan, widened window, residual form.**  With the gap assumed for `A` only and the
--   window of `A'` widened by `δ/2`, only the compressions of `A - A'` between the band and the
--   complement of the widened band enter: the Sylvester bound in both directions with separation
--   `δ/2`, and the larger of the two directed leakages bounds the difference of the projectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L482-L520
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L482-L520

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical

theorem UnitaryProducts.norm_specProj_sub_le_widened_residual {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hgap : HasGap hA m c δ) :
    ‖specProj hA (Metric.closedBall m c) - specProj hA' (Metric.closedBall m (c + δ / 2))‖
      ≤ 2 * max
          ‖(1 - specProj hA' (Metric.closedBall m (c + δ / 2))) * (A - A')
              * specProj hA (Metric.closedBall m c)‖
          ‖(1 - specProj hA (Metric.closedBall m c)) * (A - A')
              * specProj hA' (Metric.closedBall m (c + δ / 2))‖ / δ := by sorry
