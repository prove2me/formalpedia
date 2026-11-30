-- Prove2me | Theorems.hex_ff.hex_83.Thm_QEC_Coding_BDL26HistoryErrorTelescoping_intervalMap1_comp
-- name    : QEC.Coding.BDL26HistoryErrorTelescoping.intervalMap1_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T07:10:49.690193+00:00
-- url     : https://prove2.me/theorems/ff8316af-0c4c-4d95-8df0-72a510820b22
-- title:
--   BDL26 History Error Telescoping: interval Map1 comp
-- statement:
--   The BDL26 History Error Telescoping construction uses the interval Map1 comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/HistoryErrorTelescoping/Intervals.lean#L117-L121
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/HistoryErrorTelescoping/Intervals.lean#L117-L121

import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Definitions.hex_47.hex_0a.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping_Intervals
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistoryErrorTelescoping
open MultiscaleDecoder
open scoped Classical
universe u v
variable {depth : Nat} {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)] [∀ i, Fintype (C2 i)]

theorem QEC.Coding.BDL26HistoryErrorTelescoping.intervalMap1_comp (D : BDL26DecoderData depth C0 C1 C2)
    (a b c : LevelIndex depth) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    intervalMap1 D a c (hab.trans hbc) =
      (intervalMap1 D b c hbc).comp (intervalMap1 D a b hab) := by sorry
