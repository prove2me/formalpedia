-- Prove2me | Theorems.hex_e7.hex_64.Thm_Formalism_CL_CSharpG_gen
-- name    : Formalism.CL.CSharpG.gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:40:01.164805+00:00
-- url     : https://prove2.me/theorems/e76410b2-57d8-4353-98b8-127c6aea716a
-- title:
--   CSharp G: gen
-- statement:
--   The CSharp G construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L343-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L343-L360

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharpG.gen (g r : ℕ) (P : Polynomial ℚ_[p]) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) :
    ‖coeff (p ^ (g + 1) * r) (Polynomial.aeval (hh p g) P) - P.coeff r * (p:ℚ_[p])⁻¹ ^ r‖ ≤
      (p:ℝ) ^ ((r:ℝ) - ((p - 1 : ℕ) : ℝ)) := by sorry
