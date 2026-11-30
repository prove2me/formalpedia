-- Prove2me | Theorems.hex_e9.hex_0b.Thm_GlobalTheory_LKDef_HeckeTraceExample_indicator_bi
-- name    : GlobalTheory.LKDef.HeckeTraceExample.indicator_bi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:21.205174+00:00
-- url     : https://prove2.me/theorems/e90b34e4-019e-5c89-b4fa-0dd924f11f54
-- title:
--   Hecke Trace Example: indicator bi
-- statement:
--   The Hecke Trace Example construction uses the indicator bi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L120-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L120-L128

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.HeckeTraceExample
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example GlobalTheory.LKDef.Example

theorem GlobalTheory.LKDef.HeckeTraceExample.indicator_bi {H : Type} [Group H] (K : Subgroup H) :
    ∀ k ∈ K, ∀ k' ∈ K, ∀ g, Set.indicator (K : Set H) (1 : H → ℂ) (k * g * k') = Set.indicator (K : Set H) 1 g := by sorry
