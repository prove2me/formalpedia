-- Prove2me | Theorems.hex_e7.hex_1b.Thm_SparsificationLemma_Geo_stThmTau
-- name    : SparsificationLemma.Geo.stThmTau
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:25:39.715332+00:00
-- url     : https://prove2.me/theorems/e71b4737-8cc2-4e94-b8fd-ecc5ed4fe2cc
-- title:
--   Geo: st Thm Tau
-- statement:
--   The theorem for any τ ≥ 8k with (k/τ)·log₂(e·τ·τ^(2k)) ≤ ε.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Geo/Tau.lean#L38-L47
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Geo/Tau.lean#L38-L47

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_45.Def_SparsificationLemma_Geo_Defs
import Definitions.hex_42.hex_20.Def_SparsificationLemma_Geo_Thr
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_1b.hex_0d.Def_UniformInK_Spars_Thresholds
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_b4.hex_82.Def_SparsificationLemma_Geo_Tau
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Geo
open Finset Groundwork Groundwork.Sparsify CountKSat UniformInK

theorem SparsificationLemma.Geo.stThmTau : StThmTau := by sorry
