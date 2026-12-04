-- Prove2me | Theorems.hex_de.hex_f3.Thm_GlobalTheory_BotPairSmall_BlockK_mul_mem_OhE
-- name    : GlobalTheory.BotPairSmall.BlockK.mul_mem_OhE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:08.506577+00:00
-- url     : https://prove2.me/theorems/def3dfef-33bd-5ba9-a1b2-004a9a118ddd
-- title:
--   Block K: mul mem Oh E
-- statement:
--   The Block K construction uses the mul mem Oh E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVanishingLevelUnitBlockMulInvStab.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVanishingLevelUnitBlockMulInvStab.lean#L45-L47

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperOfMulEqOne
import Definitions.hex_2a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruentOneDetSubOneMemIdealMulConj
import Definitions.hex_ce.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
import Definitions.hex_44.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLimitPowersIntegralAdelesStatement
import Definitions.hex_e0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryGlueIdempotentStatement
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentDivisibleCongruentStatement
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVanishingLevelUnitBlockMulInvStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.BlockK

theorem GlobalTheory.BotPairSmall.BlockK.mul_mem_OhE {D : D7} {a : ℕ} (M M' : Matrix (Fin a) (Fin a) (AE D)) (h : ∀ i l, M i l ∈ OhE D)
    (h' : ∀ i l, M' i l ∈ OhE D) : ∀ i l, (M * M') i l ∈ OhE D := by sorry
