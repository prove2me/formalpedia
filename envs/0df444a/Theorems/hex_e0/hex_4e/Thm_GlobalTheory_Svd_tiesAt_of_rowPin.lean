-- Prove2me | Theorems.hex_e0.hex_4e.Thm_GlobalTheory_Svd_tiesAt_of_rowPin
-- name    : GlobalTheory.Svd.tiesAt_of_rowPin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:17:56.063609+00:00
-- url     : https://prove2.me/theorems/e04ec407-3e5f-5a19-8eba-ed7226af426a
-- title:
--   Svd: ties At of row Pin
-- statement:
--   The Svd construction uses the ties At of row Pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConcreteChainAgreesAtTupleOfNormalisedRows.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConcreteChainAgreesAtTupleOfNormalisedRows.lean#L11-L21

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodRelationsTrueColumnsAtTupleStatement
import Definitions.hex_47.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerTie
import Definitions.hex_15.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowPinSetDivZ
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRows
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.Svd.tiesAt_of_rowPin : ∀ (K : Ctx) (β : BPt K), β.Is (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) → ∀ μ, GlobalTheory.AtG.TiesAt β.D β.O.ex.errX β.O.X μ := by sorry
