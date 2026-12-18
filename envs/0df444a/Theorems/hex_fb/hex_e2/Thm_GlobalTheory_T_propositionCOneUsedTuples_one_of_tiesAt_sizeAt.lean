-- Prove2me | Theorems.hex_fb.hex_e2.Thm_GlobalTheory_T_propositionCOneUsedTuples_one_of_tiesAt_sizeAt
-- name    : GlobalTheory.T.propositionCOneUsedTuples_one_of_tiesAt_sizeAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:36.035999+00:00
-- url     : https://prove2.me/theorems/fbe2ed77-a4cf-5dc8-bc1c-ee813b774814
-- title:
--   T: proposition COne Used Tuples one of ties At size At
-- statement:
--   The T construction uses the proposition COne Used Tuples one of ties At size At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundConstantOneOfChainAgreementStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundConstantOneOfChainAgreementStatement.lean#L9-L10

import Mathlib
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreement
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_fa.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc GlobalTheory.Mem.Top GlobalTheory.AtG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.propositionCOneUsedTuples_one_of_tiesAt_sizeAt : JetSplitAmb → ∀ (D : D7) (L : SizeData₂ D) (EX : ErrX D) (Dx : DivX D), (∀ μ, (μ = D.what₂.mu0 ∨ ∃ w, μ = D.what₂.muAt w) → TiesAt D EX Dx μ) → (∀ i, GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.SizeAt D i) → Formalism.L2.G.Adm2InU.UsedTuplesBoundByConstant D L EX 1 := by sorry
