-- Prove2me | Theorems.hex_fe.hex_cc.Thm_P2M_PositivityTheory_RgBcC__T_f_954f77c489a8
-- name    : P2M_PositivityTheory_RgBcC__T_f_954f77c489a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:03.742079+00:00
-- url     : https://prove2.me/theorems/feccef87-f10e-5ea3-989c-7983b0b9a49f
-- title:
--   P2 M Positivity Theory Rg Bc C  T f 954f77c489a8: P2 M Positivity Theory Rg Bc C  T f 954f77c489a8
-- statement:
--   The P2 M Positivity Theory Rg Bc C  T f 954f77c489a8 construction uses the P2 M Positivity Theory Rg Bc C  T f 954f77c489a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L62-L64

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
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
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG

theorem P2M_PositivityTheory_RgBcC__T_f_954f77c489a8 : lefΓ n lam * lefT n lam = lefT n lam * lefΓ n lam := by sorry

alias «PositivityTheory».«RgBcC».«ΓT_f» := P2M_PositivityTheory_RgBcC__T_f_954f77c489a8
