-- Prove2me | Theorems.hex_fb.hex_0b.Thm_UnitaryProducts_Dressed_norm_frameExtension_le_center_profile
-- name    : UnitaryProducts.Dressed.norm_frameExtension_le_center_profile
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:02.354544+00:00
-- url     : https://prove2.me/theorems/fb0b9b1d-6c3a-5f80-9aa5-1fd3ce7112a3
-- title:
--   Dressed: norm frame Extension le center profile
-- statement:
--   the proof of Lemma A.1 from a center bound: if $\|D\|\le L$ and $\|Y(0)\|\le qL$, then
--   $\|Y(s)\|\le(q+s^2/2)L$, with $s$ the offset from the center.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointComparison.lean#L40-L47
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointComparison.lean#L40-L47

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.norm_frameExtension_le_center_profile {h D Ybar : 𝕄} (hh : h.IsHermitian)
    {q L : ℝ} (hD : ‖D‖ ≤ L)
    (hcenter : ‖frameExtension h D Ybar (1 / 2)‖ ≤ q * L) (s : ℝ) :
    ‖frameExtension h D Ybar (s+1/2)‖ ≤ (q+s^2/2)*L := by sorry
