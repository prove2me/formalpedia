-- Prove2me | Theorems.hex_e0.hex_d7.Thm_GlobalTheory_CompanionTheory_CxAvg_continuous_kron
-- name    : GlobalTheory.CompanionTheory.CxAvg.continuous_kron
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:25.875855+00:00
-- url     : https://prove2.me/theorems/e0d7f62f-2020-5e80-b693-6fd3363aed88
-- title:
--   Cx Avg: continuous kron
-- statement:
--   The Cx Avg construction uses the continuous kron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L291-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L291-L293

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
variable {n : ℕ}
local notation "KU" n => Matrix.unitaryGroup (Fin n) ℂ

theorem GlobalTheory.CompanionTheory.CxAvg.continuous_kron {X a b c d : Type*} [TopologicalSpace X] {A : X → Matrix a b ℂ} {B : X → Matrix c d ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => A x ⊗ₖ B x := by sorry
