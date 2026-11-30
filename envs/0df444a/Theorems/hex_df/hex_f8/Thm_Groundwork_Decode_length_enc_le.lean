-- Prove2me | Theorems.hex_df.hex_f8.Thm_Groundwork_Decode_length_enc_le
-- name    : Groundwork.Decode.length_enc_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:41:37.754482+00:00
-- url     : https://prove2.me/theorems/dff8c334-4083-4ae8-aab8-13843e973737
-- title:
--   Decode: length enc le
-- statement:
--   The Decode construction uses the length enc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L166-L169
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L166-L169

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3

theorem Groundwork.Decode.length_enc_le {n : ℕ} {φ : CNF n} (h : Is3CNF φ) :
    (enc φ).length ≤ n + 1 + 3 * (Nat.log2 (2 * n) + 1) * (2 * n + 1) ^ 3 := by sorry
