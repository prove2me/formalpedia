-- Prove2me | Theorems.hex_f8.hex_85.Thm_P2M_PositivityTheory_RgBcC_Cxh_clm_apply__ea24475f022b
-- name    : P2M_PositivityTheory_RgBcC_Cxh_clm_apply__ea24475f022b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:25.253127+00:00
-- url     : https://prove2.me/theorems/f8850ccd-4055-5432-9265-9a83cf26f22b
-- title:
--   P2 M Positivity Theory Rg Bc C Cxh clm apply  ea24475f022b: P2 M Positivity Theory Rg Bc C Cxh clm apply  ea24475f022b
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxh clm apply  ea24475f022b construction uses the P2 M Positivity Theory Rg Bc C Cxh clm apply  ea24475f022b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L42-L47

import Definitions.hex_fd.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
import Definitions.hex_ff.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnChartInv
import Definitions.hex_34.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_KroneckerSmoothness_FrameInvMulSymZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxh
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {lam : Fin n → ℤ}

theorem P2M_PositivityTheory_RgBcC_Cxh_clm_apply__ea24475f022b (M : Matrix (Ix n lam) (Ix n lam) ℂ) (u : EV n lam) :
    clm lam M u = ∑ i : Ix n lam × Ix n lam, (M i.1 i.2 * u i.2) • EuclideanSpace.single i.1 (1 : ℂ) := by sorry

alias «PositivityTheory».«RgBcC».«Cxh».«clm_apply'» := P2M_PositivityTheory_RgBcC_Cxh_clm_apply__ea24475f022b
