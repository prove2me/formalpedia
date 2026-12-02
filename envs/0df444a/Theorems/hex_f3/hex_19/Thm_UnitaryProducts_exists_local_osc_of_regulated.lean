-- Prove2me | Theorems.hex_f3.hex_19.Thm_UnitaryProducts_exists_local_osc_of_regulated
-- name    : UnitaryProducts.exists_local_osc_of_regulated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:03.074692+00:00
-- url     : https://prove2.me/theorems/f31942be-d29e-5e63-9f95-24cb02d1dc0a
-- title:
--   Unitary Products: exists local osc of regulated
-- statement:
--   Near a point of $[0,T]$, a regulated family oscillates by at most $\varepsilon$ on a one-sided
--   neighbourhood on each side where a one-sided limit exists.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Regulated.lean#L43-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Regulated.lean#L43-L74

module
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.exists_local_osc_of_regulated {H : ℝ → 𝕄} {T : ℝ} (hH : Regulated H 0 T) {ε : ℝ}
    (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ δ > 0, (t < T → ∀ x ∈ Ioo t (t + δ), ∀ y ∈ Ioo t (t + δ), ‖H x - H y‖ ≤ ε) ∧
      (0 < t → ∀ x ∈ Ioo (t - δ) t, ∀ y ∈ Ioo (t - δ) t, ‖H x - H y‖ ≤ ε) := by sorry
