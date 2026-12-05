-- Prove2me | Theorems.hex_e2.hex_3c.Thm_GlobalTheory_SumCount_DataCount_card_datum_le
-- name    : GlobalTheory.SumCount.DataCount.card_datum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:24:12.246144+00:00
-- url     : https://prove2.me/theorems/e23c3819-b5e9-57c8-abcc-c48270d44112
-- title:
--   Data Count: card datum le
-- statement:
--   The Data Count construction uses the card datum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumCountBoundLargeData.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumCountBoundLargeData.lean#L132-L135

import Mathlib
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfCountAtOf
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotPowSmulBoundsDvrFgModule
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumCountBoundLargeData
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SumCount GlobalTheory.SumCount.DataCount
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.SumSize GlobalTheory.RowTest
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)

theorem GlobalTheory.SumCount.DataCount.card_datum_le : (Nat.card G.Datum : ℝ) ≤ Real.exp (D.R.m * ((bigN D : ℝ) ^ 2 * (2 * sig G))) := by sorry
