-- Prove2me | Theorems.hex_ee.hex_19.Thm_PositivityTheory_Rg_BcB_CG_GelP_kernel_derivative_far_zero
-- name    : PositivityTheory.Rg.BcB.CG.GelP.kernel_derivative_far_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:38.473529+00:00
-- url     : https://prove2.me/theorems/ee1910ac-ed67-5898-a5ae-663e3053bbe8
-- title:
--   Gel P: kernel derivative far zero
-- statement:
--   The Gel P construction uses the kernel derivative far zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L42-L47

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {U : Set H} (hU : IsOpen U) {l : H → ℝ} (hl : ContinuousOn l U)
include hU hl

theorem PositivityTheory.Rg.BcB.CG.GelP.kernel_derivative_far_zero {K : H → H → A} {R : ℝ} (hR : ∀ x ∈ U, ∀ y ∈ U, R + l x < l y → K x y = 0) {x y : H} (hx : x ∈ U)
    (hy : y ∈ U) (hl' : R + l x < l y) : D1 K x y = 0 := by sorry
