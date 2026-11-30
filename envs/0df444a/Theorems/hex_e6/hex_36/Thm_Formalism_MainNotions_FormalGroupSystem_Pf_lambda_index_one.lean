-- Prove2me | Theorems.hex_e6.hex_36.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lambda_index_one
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lambda_index_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:25.925063+00:00
-- url     : https://prove2.me/theorems/e636193c-35ae-5a5f-97f9-033240ccafe1
-- title:
--   Pf: lambda index one
-- statement:
--   The Pf construction uses the lambda index one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LambdaIndexTwo.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LambdaIndexTwo.lean#L13-L14

import Definitions.hex_36.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumEOf
import Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lambda_index_one (s : Fin (G.P.n' v)) (hm : 2 ≤ G.P.m) : lamI (G.P.lam0 v) s 1 = G.P.lam0 v s ⟨0, by omega⟩ := by sorry
