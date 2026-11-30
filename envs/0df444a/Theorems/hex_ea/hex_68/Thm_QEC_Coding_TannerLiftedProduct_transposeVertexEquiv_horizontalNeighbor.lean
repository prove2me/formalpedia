-- Prove2me | Theorems.hex_ea.hex_68.Thm_QEC_Coding_TannerLiftedProduct_transposeVertexEquiv_horizontalNeighbor
-- name    : QEC.Coding.TannerLiftedProduct.transposeVertexEquiv_horizontalNeighbor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:43:50.4382+00:00
-- url     : https://prove2.me/theorems/ea688e63-5ec8-4a37-9b07-0bdaf70fe9ca
-- title:
--   Tanner Lifted Product: transpose Vertex Equiv horizontal Neighbor
-- statement:
--   Horizontal neighbours become vertical neighbours under transposition.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L284-L294
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L284-L294

import Definitions.hex_39.hex_85.Def_QEC_Coding_ExpanderCodes_LiftedProductDuality
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
import Definitions.hex_f3.hex_cc.Def_QEC_Coding_ExpanderCodes_TannerTranspose
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u v
variable {F : Type u} {G W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
omit [Field F] [Fintype F] [DecidableEq F] [Fintype G]
    [DecidableEq G] [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] [Fintype R'] [DecidableEq R']

theorem QEC.Coding.TannerLiftedProduct.transposeVertexEquiv_horizontalNeighbor
    (label targetLabel : W → G) (inverseDirection : W ≃ W)
    (hInverse : ∀ a, targetLabel (inverseDirection a) = (label a)⁻¹)
    (v : VertexIndex G) (a : W) :
    transposeVertexEquiv (horizontalNeighbor label v a) =
      verticalNeighbor targetLabel
        (transposeVertexEquiv v) (inverseDirection a) := by sorry
