-- Prove2me | Theorems.hex_ef.hex_d3.Thm_GlobalTheory_Svd_rowTwU
-- name    : GlobalTheory.Svd.rowTwU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:20:16.906555+00:00
-- url     : https://prove2.me/theorems/efd39654-2df5-5599-8ea7-8dafed4d306d
-- title:
--   Svd: row Tw U
-- statement:
--   The Svd construction uses the row Tw U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowTwUHolds.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowTwUHolds.lean#L15-L25

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_30.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryWeightModels
import Definitions.hex_0c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoRGLeKOfSize
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_86.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTwUHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Svd

theorem GlobalTheory.Svd.rowTwU : ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd), RowE Q Lk (fun _ D O _ _ => ModelsAt D O) →
    Row Q Lk fun 𝒜 _ => Closed 𝒜 fun Fm _ => GlobalTheory.TwU.RowTwU Fm := by sorry
