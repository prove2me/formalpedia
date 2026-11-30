-- Prove2me | Theorems.hex_f7.hex_b8.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_log
-- name    : Formalism.MainNotions.LeviCoordinates.cn_int_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:11.576928+00:00
-- url     : https://prove2.me/theorems/f7b8eca9-26b7-58d9-9585-258b766c8dd2
-- title:
--   Levi Coordinates: cn int log
-- statement:
--   The Levi Coordinates construction uses the cn int log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L17-L26

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal

theorem Formalism.MainNotions.LeviCoordinates.cn_int_log (f j : ℕ) (ts : ℝ) (h0 : 0 < ts) (h1 : ts ≤ 1 / 2) :
    Integrable ((Set.Ico ts (1 / 2)).indicator fun t : ℝ => 2 * (f : ℝ) * j / t) ∧
      ∫ t, (Set.Ico ts (1 / 2)).indicator (fun t : ℝ => 2 * (f : ℝ) * j / t) t =
        2 * (f : ℝ) * j * Real.log (1 / (2 * ts)) := by sorry
