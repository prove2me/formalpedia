-- Prove2me | Theorems.hex_e5.hex_3d.Thm_Eight_stKeeps
-- name    : Eight.stKeeps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:16:26.884964+00:00
-- url     : https://prove2.me/theorems/e53dddb9-3487-44db-8022-cd3f7e8b56ca
-- title:
--   Eight: st Keeps
-- statement:
--   All parts of the family `eightF` are computed in polynomial time: the number t + 1 of pieces,
--   the numbers of bits c_i^row and c_i^col and the bound t on the sizes in unary, the factor 2^t in
--   binary, and the two functions of
--   the factorizations. The paper has no sentence on the numbers; for the functions see Lemma 2 (b) of
--   the paper and `fTop_polyT`, `fBot_polyT` above.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L248-L265
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L248-L265

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
set_option autoImplicit false
section
section
open Eight
open Groundwork PaddedDescent.F ClauseBound.Alg SingleBitPieces.SecCrossing_PolyA
open SecCrossing_Cert

theorem Eight.stKeeps : StKeeps := by sorry
