-- Prove2me | Theorems.hex_e3.hex_d8.Thm_WidthThree_everyDeltaAMachine_of_subexpTM
-- name    : WidthThree.everyDeltaAMachine_of_subexpTM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:43:37.160866+00:00
-- url     : https://prove2.me/theorems/e3d80e81-c934-44af-b3b4-ffec5ba26fc8
-- title:
--   Width Three: every Delta AMachine of subexp TM
-- statement:
--   If one machine decides 3-SAT within A·2^{δn} steps for every δ > 0, then for every real δ > 0
--   some machine decides 3-SAT within c·2^{δn} steps.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/WidthThree/Rates.lean#L41-L47
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/WidthThree/Rates.lean#L41-L47

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_eb.hex_83.Def_ThmEveryDeltaStatement
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_36.hex_bf.Def_PaddedDescent_RateLemmas
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_2d.hex_10.Def_ToTuring_EndLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c2.hex_b3.Def_WidthThree_Rates
set_option autoImplicit false
section
section
open WidthThree
open Turing
open scoped NNReal

theorem WidthThree.everyDeltaAMachine_of_subexpTM (h : Sat3.SubexpTM) : Sat3.ThmEveryDelta := by sorry
