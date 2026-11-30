-- Prove2me | Theorems.hex_e5.hex_5f.Thm_CountKSat_stCntToN
-- name    : CountKSat.stCntToN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:47:07.196248+00:00
-- url     : https://prove2.me/theorems/e55ff952-9efd-4415-a702-adf3e583c3ba
-- title:
--   Count KSat: st Cnt To N
-- statement:
--   The formula read with natural numbers as variables has the same number of satisfying
--   assignments.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/InOut.lean#L42-L53
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/InOut.lean#L42-L53

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_80.hex_e6.Def_WidthK_Poly_Decode
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
set_option autoImplicit false
section
open CountKSat
open Groundwork Groundwork.Prog Groundwork.Decode Groundwork.DecodeK
open SatK (enc numSat)

theorem CountKSat.stCntToN : StCntToN := by sorry
