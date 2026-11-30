-- Prove2me | Theorems.hex_fc.hex_a3.Thm_P2M_GlobalTheory_EvenTheta_DatumBasic_wModel___8a563c26dcf6
-- name    : P2M_GlobalTheory_EvenTheta_DatumBasic_wModel___8a563c26dcf6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:20.412129+00:00
-- url     : https://prove2.me/theorems/fca39d7e-6107-5234-b35f-b23f36ba2601
-- title:
--   P2 M Global Theory Even Theta Datum Basic w Model   8a563c26dcf6: P2 M Global Theory Even Theta Datum Basic w Model   8a563c26dcf6
-- statement:
--   The P2 M Global Theory Even Theta Datum Basic w Model   8a563c26dcf6 construction uses the P2 M Global Theory Even Theta Datum Basic w Model   8a563c26dcf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntSerOfIsWq.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntSerOfIsWq.lean#L17-L40

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.DatumBasic
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_EvenTheta_DatumBasic_wModel___8a563c26dcf6 (lam : Qbar →+* ℂ_[p]) {Λ : AddSubgroup ℂ} (h2 : g2 Λ ∈ Qbar) (h3 : g3 Λ ∈ Qbar)
    (hd : TaylorLogMetric.discr Λ = 1) : (wModel lam Λ).Δ = 1 := by sorry

alias «GlobalTheory».«EvenTheta».«DatumBasic».«wModel_Δ» := P2M_GlobalTheory_EvenTheta_DatumBasic_wModel___8a563c26dcf6
