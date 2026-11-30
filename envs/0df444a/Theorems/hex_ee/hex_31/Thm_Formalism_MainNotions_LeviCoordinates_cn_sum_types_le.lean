-- Prove2me | Theorems.hex_ee.hex_31.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_types_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_sum_types_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:16.778181+00:00
-- url     : https://prove2.me/theorems/ee31f0d5-335d-5eac-bc67-20990791131e
-- title:
--   Levi Coordinates: cn sum types le
-- statement:
--   The Levi Coordinates construction uses the cn sum types le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L122-L134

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

theorem Formalism.MainNotions.LeviCoordinates.cn_sum_types_le (q : ℕ) (T : ∀ J : ℕ, Composition J → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ J ∈ Finset.Icc 1 q, ∀ c, T J c ≤ B) : ∑ J ∈ Finset.Icc 1 q, ∑ c, T J c ≤ 2 ^ q * B := by sorry
