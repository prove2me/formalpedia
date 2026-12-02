-- Prove2me | Theorems.hex_eb.hex_de.Thm_UnitaryProducts_norm_sub_le_directed_of_lt_one
-- name    : UnitaryProducts.norm_sub_le_directed_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:05.629203+00:00
-- url     : https://prove2.me/theorems/ebdeb4ae-cc82-528f-b48c-98c839c40d16
-- title:
--   Unitary Products: norm sub le directed of lt one
-- statement:
--   Below distance one, the two directed projection errors agree: for orthogonal projectors with
--   $\|P - Q\| < 1$, $\|P - Q\| \le \|(1 - Q)P\|$. In the proof of the unnumbered endpoint projector
--   estimate
--   (`endpoint_projector_bound`) it replaces the paper's equal-rank identity
--   $\|P_t - \tilde P_t\| = \|(1 - \tilde P_t)P_t\|$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectionGeometry.lean#L161-L199
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectionGeometry.lean#L161-L199

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
set_option autoImplicit true
@[expose] public section
public section
open scoped InnerProductSpace Matrix.Norms.L2Operator
open UnitaryProducts

theorem UnitaryProducts.norm_sub_le_directed_of_lt_one {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hclose : ‖P - Q‖ < 1) :
    ‖P - Q‖ ≤ ‖(1 - Q) * P‖ := by sorry
