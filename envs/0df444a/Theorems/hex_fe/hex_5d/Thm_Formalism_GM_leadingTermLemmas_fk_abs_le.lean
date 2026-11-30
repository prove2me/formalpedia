-- Prove2me | Theorems.hex_fe.hex_5d.Thm_Formalism_GM_leadingTermLemmas_fk_abs_le
-- name    : Formalism.GM.leadingTermLemmas.fk_abs_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:25:08.303875+00:00
-- url     : https://prove2.me/theorems/fe5dd81c-3c7c-45ae-844e-fc70c1d0701c
-- title:
--   leading Term Lemmas: fk abs le
-- statement:
--   The leading Term Lemmas construction uses the fk abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L132-L139

import Definitions.hex_e3.hex_21.Def_Formalism_MahlerMeasure_HasOrder
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.leadingTermLemmas
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Formalism.GM.leadingTermLemmas.fk_abs_le (F G : MvPolynomial σ ℝ) : 2 * |fk F G| ≤ fk F F + fk G G := by sorry
