-- Prove2me | Theorems.hex_dc.hex_c2.Thm_UnitaryProducts_inverseLevelTime_variation_norm_sub_le
-- name    : UnitaryProducts.inverseLevelTime_variation_norm_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:34.742384+00:00
-- url     : https://prove2.me/theorems/dcc2fbf0-9416-5034-aca3-a8183803c87d
-- title:
--   Unitary Products: inverse Level Time variation norm sub le
-- statement:
--   **Checkpoint lemma for the variation** (the variation bound of Remark 3.9).  Between
--   consecutive inverse levels of
--   the total variation, `H` moves by at most `V_0^T(H) / n`, that is $\ell/n$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L54-L63
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L54-L63

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.inverseLevelTime_variation_norm_sub_le {H : ℝ → 𝕄} {T : ℝ}
    (hbv : BoundedVariationOn H (Icc 0 T)) (hT : 0 ≤ T) {n j : ℕ} (hj : j < n)
    {x y : ℝ}
    (hx : x ∈ Ioo (inverseLevelTime (variationGauge H 0) T n j)
      (inverseLevelTime (variationGauge H 0) T n (j + 1)))
    (hy : y ∈ Ioo (inverseLevelTime (variationGauge H 0) T n j)
      (inverseLevelTime (variationGauge H 0) T n (j + 1))) :
    ‖H x - H y‖ ≤ variationGauge H 0 T / n := by sorry
