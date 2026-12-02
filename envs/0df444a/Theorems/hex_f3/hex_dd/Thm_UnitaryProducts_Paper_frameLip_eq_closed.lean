-- Prove2me | Theorems.hex_f3.hex_dd.Thm_UnitaryProducts_Paper_frameLip_eq_closed
-- name    : UnitaryProducts.Paper.frameLip_eq_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:30.946412+00:00
-- url     : https://prove2.me/theorems/f3dd229a-618d-5f31-a4f6-57626c6d648f
-- title:
--   Paper: frame Lip eq closed
-- statement:
--   The derivative of (eq:N-def) on $(0, 2\pi)$ (proof of the walk comparison):
--   $\mathcal N'(x) = -2/x^3 + \cot(x/2)/(2x^2) + 1/(4x\sin^2(x/2))$. The proof differentiates
--   $1/x^2 - \cos(x/2)/(2x\sin(x/2))$, which is `frameMult` near $x$, and compares with
--   `hasDerivAt_frameMult`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L123-L147
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L123-L147

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts

theorem UnitaryProducts.Paper.frameLip_eq_closed {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameLip x = -2/x^3+Real.cot (x/2)/(2*x^2)+1/(4*x*Real.sin (x/2)^2) := by sorry
