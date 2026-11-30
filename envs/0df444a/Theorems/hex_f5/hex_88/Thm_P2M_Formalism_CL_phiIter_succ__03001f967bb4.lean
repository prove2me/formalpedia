-- Prove2me | Theorems.hex_f5.hex_88.Thm_P2M_Formalism_CL_phiIter_succ__03001f967bb4
-- name    : P2M_Formalism_CL_phiIter_succ__03001f967bb4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:34.740146+00:00
-- url     : https://prove2.me/theorems/f58874a3-8ac4-4117-80c8-b2b8048778ff
-- title:
--   P2 M Formalism CL phi Iter succ  03001f967bb4: P2 M Formalism CL phi Iter succ  03001f967bb4
-- statement:
--   The P2 M Formalism CL phi Iter succ  03001f967bb4 construction uses the P2 M Formalism CL phi Iter succ  03001f967bb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L53-L54

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]

theorem P2M_Formalism_CL_phiIter_succ__03001f967bb4 (g : ℕ) : phiIter p (g + 1) = (phiPoly p).comp (phiIter p g) := by sorry

alias «Formalism».«CL».«phiIter_succ'» := P2M_Formalism_CL_phiIter_succ__03001f967bb4
