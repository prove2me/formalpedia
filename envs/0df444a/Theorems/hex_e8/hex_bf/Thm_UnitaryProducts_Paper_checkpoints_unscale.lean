-- Prove2me | Theorems.hex_e8.hex_bf.Thm_UnitaryProducts_Paper_checkpoints_unscale
-- name    : UnitaryProducts.Paper.checkpoints_unscale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:26:41.612442+00:00
-- url     : https://prove2.me/theorems/e8bf8ebb-e8e5-5916-b837-665cea2d07b5
-- title:
--   Paper: checkpoints unscale
-- statement:
--   Supports the bridge `midpoint_product_error_and_infimum_of_path`: checkpoints $t_j$ on $[0,T]$
--   scale to checkpoints $t_j/T$ on $[0,1]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L146-L150
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L146-L150

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.checkpoints_unscale {G : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) {n : ℕ} {t : ℕ → ℝ}
    (ht : (variationCheckpoints G T n).2.1 t) (H : ℝ → 𝕄) :
    (variationCheckpoints H 1 n).2.1 (fun j ↦ t j / T) := by sorry
