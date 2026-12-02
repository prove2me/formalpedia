-- Prove2me | Theorems.hex_ec.hex_8b.Thm_UnitaryProducts_Dressed_norm_borrowed_taylor_right
-- name    : UnitaryProducts.Dressed.norm_borrowed_taylor_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:50.612435+00:00
-- url     : https://prove2.me/theorems/ec8b05af-74ca-5163-b5e6-fbbe45d5fe1c
-- title:
--   Dressed: norm borrowed taylor right
-- statement:
--   Taylor remainder with the derivative taken at a later point $c\ge b$:
--   $\|K(b)-K(a)-(b-a)K'(c)\|\le M((c-a)(b-a)-(b-a)^2/2)$ when $K'$ is $M$-Lipschitz. Used for the
--   first half cell, which borrows the slope of the sample $K(1)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/UnitStepPathDAT.lean#L43-L69
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/UnitStepPathDAT.lean#L43-L69

module
public import Mathlib
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.norm_borrowed_taylor_right {K Kd : ℝ → 𝕄} {A B a b c M : ℝ}
    (hder : ∀ t ∈ Icc A B, HasDerivWithinAt K (Kd t) (Icc A B) t)
    (hlip : ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, ‖Kd t - Kd s‖ ≤ M * |t - s|)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (hc : c ∈ Icc A B)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ‖K b-K a-(b-a) • Kd c‖ ≤ M*((c-a)*(b-a)-(b-a)^2/2) := by sorry
