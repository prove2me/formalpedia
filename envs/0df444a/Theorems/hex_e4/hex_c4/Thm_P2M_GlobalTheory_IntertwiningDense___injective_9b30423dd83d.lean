-- Prove2me | Theorems.hex_e4.hex_c4.Thm_P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
-- name    : P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:49:14.887063+00:00
-- url     : https://prove2.me/theorems/e4c40dbe-28b6-59e5-a784-d5a5d900fbd3
-- title:
--   P2 M Global Theory Intertwining Dense   injective 9b30423dd83d: P2 M Global Theory Intertwining Dense   injective 9b30423dd83d
-- statement:
--   The P2 M Global Theory Intertwining Dense   injective 9b30423dd83d construction uses the P2 M Global Theory Intertwining Dense   injective 9b30423dd83d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedIntertwiningIntegralNonzero.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InducedIntertwiningIntegralNonzero.lean#L130-L144

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.IntertwiningDense
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d (I : IndModule ε) : Function.Injective I.ι := by sorry

alias «GlobalTheory».«IntertwiningDense».«ι_injective» := P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
