-- Prove2me | Theorems.hex_ea.hex_e5.Thm_RecursionToBound_thresholds_polyT
-- name    : RecursionToBound.thresholds_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:13:59.128954+00:00
-- url     : https://prove2.me/theorems/eae5d8ef-0c86-4c28-aef2-ec6e65a870ce
-- title:
--   Recursion To Bound: thresholds poly T
-- statement:
--   The threshold θ_i is polynomial-time jointly in k, r and i, if i is given in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Thresholds.lean#L74-L75
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Thresholds.lean#L74-L75

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_30.hex_c5.Def_StepSparsify_CertThCal
import Definitions.hex_8a.hex_8d.Def_UniformInK_Cert_Sparsify
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Sparsify WidthK.Prog CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert UniformInK UniformInK.CertSparsify SparsificationLemma
variable {α : Type} [Enc α]

theorem RecursionToBound.thresholds_polyT {k i : α → ℕ} {r : α → ℕ × ℕ} (hk : PolyT k) (hr : PolyT r) (hi : Unary i) : PolyT fun x => thresholds (k x) (r x) (i x) := by sorry
