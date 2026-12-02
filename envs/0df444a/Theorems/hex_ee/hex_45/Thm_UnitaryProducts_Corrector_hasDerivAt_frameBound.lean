-- Prove2me | Theorems.hex_ee.hex_45.Thm_UnitaryProducts_Corrector_hasDerivAt_frameBound
-- name    : UnitaryProducts.Corrector.hasDerivAt_frameBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:13.054441+00:00
-- url     : https://prove2.me/theorems/ee45cfe1-c3b0-516f-b574-b394263c8dfe
-- title:
--   Corrector: has Deriv At frame Bound
-- statement:
--   Termwise differentiation of the partial-fraction coefficient series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L108-L129
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L108-L129

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.hasDerivAt_frameBound {x : ℝ} (hx : |x| < 2 * π) :
    HasDerivAt frameBound (frameLip x) x := by sorry
