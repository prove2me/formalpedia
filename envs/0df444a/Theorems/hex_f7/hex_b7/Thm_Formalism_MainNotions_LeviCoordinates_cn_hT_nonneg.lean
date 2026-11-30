-- Prove2me | Theorems.hex_f7.hex_b7.Thm_Formalism_MainNotions_LeviCoordinates_cn_hT_nonneg
-- name    : Formalism.MainNotions.LeviCoordinates.cn_hT_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:03.675146+00:00
-- url     : https://prove2.me/theorems/f7b74a34-086b-5314-8c0e-c399ad4788a8
-- title:
--   Levi Coordinates: cn h T nonneg
-- statement:
--   The Levi Coordinates construction uses the cn h T nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L21-L22

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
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

theorem Formalism.MainNotions.LeviCoordinates.cn_hT_nonneg (f n0 j : ℕ) (s : ℝ) : 0 ≤ cn_hT f n0 j s := by sorry
