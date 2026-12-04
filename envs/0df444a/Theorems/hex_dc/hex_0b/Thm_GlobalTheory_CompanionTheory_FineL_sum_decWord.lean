-- Prove2me | Theorems.hex_dc.hex_0b.Thm_GlobalTheory_CompanionTheory_FineL_sum_decWord
-- name    : GlobalTheory.CompanionTheory.FineL.sum_decWord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:40:24.463478+00:00
-- url     : https://prove2.me/theorems/dc0b60fe-60a8-5bb8-a861-c29dab175376
-- title:
--   Fine L: sum dec Word
-- statement:
--   The Fine L construction uses the sum dec Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepJacquetWordMultiplicity.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepJacquetWordMultiplicity.lean#L29-L32

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_61.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepJacquetWordMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FineL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.FineL.sum_decWord (Γ : Segment k) : ∑ a, ((decWord Γ).get a).1 = Γ.deg := by sorry
