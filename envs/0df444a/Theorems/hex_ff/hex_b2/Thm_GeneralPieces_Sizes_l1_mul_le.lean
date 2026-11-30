-- Prove2me | Theorems.hex_ff.hex_b2.Thm_GeneralPieces_Sizes_l1_mul_le
-- name    : GeneralPieces.Sizes.l1_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:37:14.255686+00:00
-- url     : https://prove2.me/theorems/ffb26b46-5147-4d0f-a4f9-3c873da46ce4
-- title:
--   Sizes: l1 mul le
-- statement:
--   The Sizes construction uses the l1 mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Sizes.lean#L251-L259
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Ring/Sizes.lean#L251-L259

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_01.hex_2f.Def_GeneralPieces_Ring_Lex
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_6a.hex_4d.Def_GeneralPieces_Ring_Sizes
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Sizes
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring

theorem GeneralPieces.Sizes.l1_mul_le (a b : V) : l1 (a * b) ≤ l1 a * l1 b := by sorry
