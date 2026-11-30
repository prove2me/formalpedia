-- Prove2me | Theorems.hex_db.hex_c5.Thm_Wrap_everyWrapperOfACounterDecidesEveryDelta
-- name    : Wrap.everyWrapperOfACounterDecidesEveryDelta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:29:08.209799+00:00
-- url     : https://prove2.me/theorems/dbc5cb3b-ba46-4e3a-80fd-4b6fcd7c0436
-- title:
--   Wrap: every Wrapper Of ACounter Decides Every Delta
-- statement:
--   Every wrapper of a machine that counts, with «some bit is 1» after it, decides 3-SAT on the
--   plain code within c·2^{δn} steps, for every δ > 0: by `wrapped_time_le`, c·2^{δn} covers the time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/Main.lean#L77-L81
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/Main.lean#L77-L81

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_1f.Def_Wrap_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_48.hex_25.Def_VariableBound_Paper_Rename_End
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
set_option autoImplicit false
section
section
open Wrap
open Turing Groundwork
open scoped NNReal

theorem Wrap.everyWrapperOfACounterDecidesEveryDelta : EveryWrapperOfACounterDecidesEveryDelta := by sorry
