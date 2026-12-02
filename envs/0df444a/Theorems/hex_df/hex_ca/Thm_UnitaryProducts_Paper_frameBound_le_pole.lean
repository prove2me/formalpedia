-- Prove2me | Theorems.hex_df.hex_ca.Thm_UnitaryProducts_Paper_frameBound_le_pole
-- name    : UnitaryProducts.Paper.frameBound_le_pole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:07.14007+00:00
-- url     : https://prove2.me/theorems/dfcafd63-a0e8-533c-8472-95db17dd1de1
-- title:
--   Paper: frame Bound le pole
-- statement:
--   §4.3: $\mathcal N(w) \le \pi/(6(2\pi - w))$ on $[0, 2\pi)$, from
--   $4\pi^2 - w^2 \ge 2\pi(2\pi - w)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivativeBounds.lean#L78-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivativeBounds.lean#L78-L86

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex UnitaryProducts.Corrector UnitaryProducts Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.frameBound_le_pole {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    frameBound w ≤ π/(6*(2*π-w)) := by sorry
