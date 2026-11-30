-- Prove2me | Theorems.hex_de.hex_74.Thm_Formalism_MainNotions_LeviCoordinates_cn_la_mem
-- name    : Formalism.MainNotions.LeviCoordinates.cn_la_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:03:12.141145+00:00
-- url     : https://prove2.me/theorems/de74da33-1011-59f7-b39c-5df53d889545
-- title:
--   Levi Coordinates: cn la mem
-- statement:
--   The Levi Coordinates construction uses the cn la mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L77-L93

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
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

theorem Formalism.MainNotions.LeviCoordinates.cn_la_mem {a : ℕ} {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) (r : cn_Root a) : 0 < cn_la t r ∧ cn_la t r < 1 := by sorry
