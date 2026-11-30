-- Prove2me | Theorems.hex_e6.hex_43.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurable_la
-- name    : Formalism.MainNotions.LeviCoordinates.cn_measurable_la
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:13.994825+00:00
-- url     : https://prove2.me/theorems/e64339b6-c11e-5fad-b723-f7a05e2bf6e8
-- title:
--   Levi Coordinates: cn measurable la
-- statement:
--   The Levi Coordinates construction uses the cn measurable la property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L24-L29

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_measurable_la {a : ℕ} (r : cn_Root a) : Measurable fun t : Fin a → ℝ => cn_la t r := by sorry
