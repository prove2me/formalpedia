-- Prove2me | Theorems.hex_fd.hex_79.Thm_Eight_ViaGrouping_psiLt_col
-- name    : Eight.ViaGrouping.psiLt_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:06:59.549031+00:00
-- url     : https://prove2.me/theorems/fd79f33e-9779-4c49-a4be-e37013ee8c32
-- title:
--   Via Grouping: psi Lt col
-- statement:
--   Ψ_{j,j'} of the column network that Algorithm 1 runs, for j < j'.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/GridPsi.lean#L84-L100
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/GridPsi.lean#L84-L100

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_8d.Def_Eight_ViaGrouping_GridPsiDefs
import Definitions.hex_73.hex_c4.Def_Eight_ViaGrouping_LevelDefs
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Definitions.hex_b1.hex_a6.Def_Eight_Level_Presents
import Definitions.hex_99.hex_09.Def_Eight_Level_Cert
import Mathlib.Tactic
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Stepped Eight.SecNetworks Eight.Level

theorem Eight.ViaGrouping.psiLt_col {g lam : ℕ} (hlam : 1 ≤ lam) (y : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) {a b : Fin g} (hab : a < b) {z z' : List Bool}
    (hz : z.length = g * (g * g) * lam) (hz' : z'.length = g * (g * g) * lam) :
    psiLt g true lam y a b z z' = (netOfι g true lam y Rm).Ψ a b z z' := by sorry
