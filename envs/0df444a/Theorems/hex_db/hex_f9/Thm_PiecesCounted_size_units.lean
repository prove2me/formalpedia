-- Prove2me | Theorems.hex_db.hex_f9.Thm_PiecesCounted_size_units
-- name    : PiecesCounted.size_units
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:19:35.196365+00:00
-- url     : https://prove2.me/theorems/dbf96a21-eca3-48ce-97aa-6831a410cb73
-- title:
--   Pieces Counted: size units
-- statement:
--   A list of n units has size 2n + 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Sizes.lean#L28-L33
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesCounted/Sizes.lean#L28-L33

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9a.hex_9e.Def_PiecesCounted_Basic
import Definitions.hex_07.hex_a1.Def_GeneralPieces_DefGenPieces_Conv
import Mathlib.Tactic
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog

theorem PiecesCounted.size_units (l : List Unit) : size l = 2 * l.length + 1 := by sorry
