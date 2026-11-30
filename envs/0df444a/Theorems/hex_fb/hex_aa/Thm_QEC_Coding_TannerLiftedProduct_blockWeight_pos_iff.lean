-- Prove2me | Theorems.hex_fb.hex_aa.Thm_QEC_Coding_TannerLiftedProduct_blockWeight_pos_iff
-- name    : QEC.Coding.TannerLiftedProduct.blockWeight_pos_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T07:45:42.811617+00:00
-- url     : https://prove2.me/theorems/fbaa91de-3ba1-4f9d-825c-81ad20ad5c6f
-- title:
--   Tanner Lifted Product: block Weight pos iff
-- statement:
--   A nonzero middle chain has positive source block weight.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerBlockWeight.lean#L1065-L1069
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerBlockWeight.lean#L1065-L1069

import Definitions.hex_0b.hex_bd.Def_QEC_Coding_ExpanderCodes_TannerLiftedProduct
import Definitions.hex_1a.hex_08.Def_QEC_Coding_ExpanderCodes_LocallyMinimalDistance
import Definitions.hex_cf.hex_83.Def_QEC_Coding_ExpanderCodes_LocalStarExpansion
import Definitions.hex_8d.hex_d1.Def_QEC_Coding_ExpanderCodes_TannerBlockWeight
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u v
variable {F : Type u} {G W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
omit [Fintype F] [Group G] [DecidableEq G] [DecidableEq W]
    [DecidableEq R] [DecidableEq R']

theorem QEC.Coding.TannerLiftedProduct.blockWeight_pos_iff
    (c : Word F
      (LiftedProduct.QubitIndex (Fin 2 × R) W W (Fin 2 × R') G)) :
    0 < blockWeight c ↔ c ≠ 0 := by sorry
