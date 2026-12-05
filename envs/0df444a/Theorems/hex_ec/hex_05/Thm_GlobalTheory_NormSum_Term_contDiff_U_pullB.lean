-- Prove2me | Theorems.hex_ec.hex_05.Thm_GlobalTheory_NormSum_Term_contDiff_U_pullB
-- name    : GlobalTheory.NormSum.Term.contDiff_U_pullB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:53:22.333597+00:00
-- url     : https://prove2.me/theorems/ec05ac56-3a03-5ba3-afdf-4f17378bc8d4
-- title:
--   Term: cont Diff U pull B
-- statement:
--   The Term construction uses the cont Diff U pull B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicValuationThetaKernelJetBound.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicValuationThetaKernelJetBound.lean#L159-L167

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term

theorem GlobalTheory.NormSum.Term.contDiff_U_pullB (D : D7) (T : Tor D) {a d r : ℕ} (b : Fin r → Matrix (Fin d) (Fin a) D.host.E)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) (s : VC D a d) (n : ℕ) : ContDiff ℂ n (U D T s (pullB D T b g)) := by sorry
