-- Prove2me | Theorems.hex_f1.hex_0c.Thm_GlobalTheory_DedekindZetaBound_one_le_zetaE_and_le
-- name    : GlobalTheory.DedekindZetaBound.one_le_zetaE_and_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:44:16.605129+00:00
-- url     : https://prove2.me/theorems/f10c0a3c-2507-5291-91cb-018c619f1593
-- title:
--   Dedekind Zeta Bound: one le zeta E and le
-- statement:
--   The Dedekind Zeta Bound construction uses the one le zeta E and le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeDedekindZetaRealValueAndLeZetaPow.lean#L54-L75

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_9d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.DedekindZetaBound

theorem GlobalTheory.DedekindZetaBound.one_le_zetaE_and_le : ∀ (E : Type) [Field E] [NumberField E] (l : ℕ), 2 ≤ l →
    1 ≤ zetaE E l ∧ zetaE E l ≤ (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) ^ Module.finrank ℚ E := by sorry
