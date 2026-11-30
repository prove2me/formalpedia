-- Prove2me | Theorems.hex_e6.hex_04.Thm_Formalism_MainNotions_LeviCoordinates_cu_haarGrowth_of
-- name    : Formalism.MainNotions.LeviCoordinates.cu_haarGrowth_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:10.786108+00:00
-- url     : https://prove2.me/theorems/e6044b45-0930-5261-b848-dc7d37435a33
-- title:
--   Levi Coordinates: cu haar Growth of
-- statement:
--   The Levi Coordinates construction uses the cu haar Growth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionStatementOfFinal.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionStatementOfFinal.lean#L18-L33

import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cu_haarGrowth_of (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hL : cu.LocGrowth X) : cu.HaarGrowth X := by sorry
