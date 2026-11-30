-- Prove2me | Theorems.hex_e0.hex_ba.Thm_Groundwork_Prog_size_lit_le
-- name    : Groundwork.Prog.size_lit_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:35:56.951216+00:00
-- url     : https://prove2.me/theorems/e0bac985-5c6d-48fc-b1b3-4cfa089acd36
-- title:
--   Prog: size lit le
-- statement:
--   The Prog construction uses the size lit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Sat.lean#L60-L63
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Sat.lean#L60-L63

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_64.hex_17.Def_StepMachines_Prog_Walk
import Definitions.hex_df.hex_52.Def_StepMachines_Prog_Comb
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
set_option autoImplicit false
section
open Groundwork Groundwork.Prog
open Groundwork.Sparsify (leaves rootP stepP)

theorem Groundwork.Prog.size_lit_le {l : ℕ × Bool} {n : ℕ} (h : l.1 < n) : size l ≤ n + 2 := by sorry
