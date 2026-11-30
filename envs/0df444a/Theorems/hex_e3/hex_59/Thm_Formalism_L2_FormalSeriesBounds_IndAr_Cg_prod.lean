-- Prove2me | Theorems.hex_e3.hex_59.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_prod
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.Cg.prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:32.964719+00:00
-- url     : https://prove2.me/theorems/e359fd00-82e3-58c2-bfd9-1524fe852331
-- title:
--   Cg: prod
-- statement:
--   The Cg construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L124-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L124-L136

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.Cg.prod {ι : Type} (s : Finset ι) {f g : ι → C} (hf : ∀ i ∈ s, V.Ge 0 (f i)) (hg : ∀ i ∈ s, V.Ge 0 (g i))
    {δ : ℝ} (h : ∀ i ∈ s, Cg V δ (f i) (g i)) : Cg V δ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by sorry
