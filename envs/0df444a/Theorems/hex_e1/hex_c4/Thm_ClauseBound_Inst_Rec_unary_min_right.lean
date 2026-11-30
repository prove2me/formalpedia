-- Prove2me | Theorems.hex_e1.hex_c4.Thm_ClauseBound_Inst_Rec_unary_min_right
-- name    : ClauseBound.Inst.Rec.unary_min_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:30:57.417837+00:00
-- url     : https://prove2.me/theorems/e1c48d36-852c-4abc-afcc-7322e808f489
-- title:
--   Rec: unary min right
-- statement:
--   The Rec construction uses the unary min right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L186-L187
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L186-L187

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_71.Def_ClauseBound_Alg_Data
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Rec
open Finset Polynomial Groundwork PaddedDescent.F ClauseBound.Rec
variable {α β : Type} [Enc α] [Enc β]

theorem ClauseBound.Inst.Rec.unary_min_right {f g : α → ℕ} (hf : PolyT f) (hg : Unary g) : Unary fun x => min (f x) (g x) := by sorry
