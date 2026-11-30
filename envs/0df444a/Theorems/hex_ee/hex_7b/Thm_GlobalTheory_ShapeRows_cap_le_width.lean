-- Prove2me | Theorems.hex_ee.hex_7b.Thm_GlobalTheory_ShapeRows_cap_le_width
-- name    : GlobalTheory.ShapeRows.cap_le_width
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:52.629133+00:00
-- url     : https://prove2.me/theorems/ee7b93d9-de40-5b1d-b398-6cf9b6bf5676
-- title:
--   Shape Rows: cap le width
-- statement:
--   The Shape Rows construction uses the cap le width property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CapLeWidth.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CapLeWidth.lean#L47-L71

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BTLeFiveQuarters
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WPlPos
import Definitions.hex_25.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExcessMemIcc
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRangeSplit
import Definitions.hex_f0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoWLeFirstRow
import Definitions.hex_98.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuDCardLeASq
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankTwoLogbFiveSqLe
import Definitions.hex_47.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XLeA
import Definitions.hex_47.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleOneLtA
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlLeParams
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLe
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeRows

theorem GlobalTheory.ShapeRows.cap_le_width : ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, ∀ (u : (Fm.D x i).what₂.Word), ∀ j < (Fm.D x i).R.m, ∀ (z : Bool × HH (Fm.D x i)), (if IsTopPl (Fm.D x i) z then (((nuD (Fm.D x i) u j z).rowLen 1 : ℕ) : ℝ) else (((nuD (Fm.D x i) u j z).rowLen 0 : ℕ) : ℝ)) ≤ (Fm.L x i).sc.b + (Fm.L x i).etaSz + 1 + 3 * (Fm.L x i).Sc := by sorry
