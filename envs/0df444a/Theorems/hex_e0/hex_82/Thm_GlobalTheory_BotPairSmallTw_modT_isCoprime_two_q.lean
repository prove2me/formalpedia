-- Prove2me | Theorems.hex_e0.hex_82.Thm_GlobalTheory_BotPairSmallTw_modT_isCoprime_two_q
-- name    : GlobalTheory.BotPairSmallTw.modT_isCoprime_two_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:10.190394+00:00
-- url     : https://prove2.me/theorems/e082266c-baaf-53d1-84d9-624403281eb4
-- title:
--   Bot Pair Small Tw: mod T is Coprime two q
-- statement:
--   The Bot Pair Small Tw construction uses the mod T is Coprime two q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairSmallMemberTwistedTuple.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairSmallMemberTwistedTuple.lean#L64-L83

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_c7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongOneInvMulIff
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperOfMulEqOne
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMulMemHatId
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondESupConj
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridNuUnitTrivial
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumFixEig
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorConjIsThetaSomeLevel
import Definitions.hex_f2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorFixedPrincipalCongruenceStatement
import Definitions.hex_6f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorBlockLevelUnimodularEigenStatement
import Definitions.hex_9e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModulusStandardThetaPresentationStatement
import Definitions.hex_86.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTMulConjLe
import Definitions.hex_a7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTSupConj
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
import Definitions.hex_9e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberTwistedTuple
import Theorems.hex_79.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_AdmissibleUnits_span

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
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmallTw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.BotPairSmallTw.modT_isCoprime_two_q {μ₀ : T} (hL : L.Is μ₀) (hpq : Nat.Coprime D.host.pde (D.host.QS * D.host.q)) (hpq' : Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (G : GridData L sc) (t : T) : IsCoprime (modT G t) (Ideal.span {((D.host.QS * D.host.q : ℕ) : 𝓞 D.host.E)}) := by sorry
