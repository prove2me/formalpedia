-- Prove2me | Theorems.hex_e7.hex_50.Thm_P2M_PositivityTheory_RgBcC_herm_conj__7aa154494f58
-- name    : P2M_PositivityTheory_RgBcC_herm_conj__7aa154494f58
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:26.329645+00:00
-- url     : https://prove2.me/theorems/e750c45d-b5c4-51cb-acb3-020d79b40c5f
-- title:
--   P2 M Positivity Theory Rg Bc C herm conj  7aa154494f58: P2 M Positivity Theory Rg Bc C herm conj  7aa154494f58
-- statement:
--   The P2 M Positivity Theory Rg Bc C herm conj  7aa154494f58 construction uses the P2 M Positivity Theory Rg Bc C herm conj  7aa154494f58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L23-L24

import Definitions.hex_8c.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrameZeroApply
import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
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
local notation "𝟙W" => (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)
local notation "𝟙Λ" => (1 : Matrix (Finset (Md n)) (Finset (Md n)) ℂ)

theorem P2M_PositivityTheory_RgBcC_herm_conj__7aa154494f58 {x H : Mat n} (hH : H.IsHermitian) : (xᴴ * H * x).IsHermitian := by sorry

alias «PositivityTheory».«RgBcC».«herm_conj'» := P2M_PositivityTheory_RgBcC_herm_conj__7aa154494f58
