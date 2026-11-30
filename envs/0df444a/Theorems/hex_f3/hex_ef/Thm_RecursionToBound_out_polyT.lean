-- Prove2me | Theorems.hex_f3.hex_ef.Thm_RecursionToBound_out_polyT
-- name    : RecursionToBound.out_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:22:27.496864+00:00
-- url     : https://prove2.me/theorems/f3efef04-a4be-419a-bcc9-8a907a65b5ff
-- title:
--   Recursion To Bound: out poly T
-- statement:
--   The output at a node is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Top.lean#L80-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Top.lean#L80-L82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_aa.hex_8e.Def_StepSparsify_CertWalk
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert ClauseBound.Alg UniformInK VariableBound SparsificationLemma
variable {α : Type} [Enc α]

theorem RecursionToBound.out_polyT {x : α → CNode} (hx : PolyT x) : PolyT fun a => out (x a) := by sorry
