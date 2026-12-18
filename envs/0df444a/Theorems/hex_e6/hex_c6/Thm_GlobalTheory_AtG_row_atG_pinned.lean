-- Prove2me | Theorems.hex_e6.hex_c6.Thm_GlobalTheory_AtG_row_atG_pinned
-- name    : GlobalTheory.AtG.row_atG_pinned
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:22:56.477547+00:00
-- url     : https://prove2.me/theorems/e6c635cd-004d-588f-8d8f-96003ce4aa4a
-- title:
--   At G: row at G pinned
-- statement:
--   The At G construction uses the row at G pinned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodValuationsTypePrimesOfJetTableSplitPrime.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodValuationsTypePrimesOfJetTableSplitPrime.lean#L11-L14

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_a9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimePeriodRowOfConstructedPointChainsStatement
import Definitions.hex_de.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRowsStatement
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationsTypePrimesOfJetTableSplitPrime
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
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
open GlobalTheory GlobalTheory.AtG

theorem GlobalTheory.AtG.row_atG_pinned : GlobalTheory.AtG.JetSplitAmb → ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd), (∀ K X f T c, Q K X f T c → (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) K X f T c) → AllBundlePointProperties.ArithmeticConditionAtBundlePoints Q Lk := by sorry
