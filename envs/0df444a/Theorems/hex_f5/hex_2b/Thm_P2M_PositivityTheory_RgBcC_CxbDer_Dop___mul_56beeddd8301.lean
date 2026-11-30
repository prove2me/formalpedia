-- Prove2me | Theorems.hex_f5.hex_2b.Thm_P2M_PositivityTheory_RgBcC_CxbDer_Dop___mul_56beeddd8301
-- name    : P2M_PositivityTheory_RgBcC_CxbDer_Dop___mul_56beeddd8301
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:32.046557+00:00
-- url     : https://prove2.me/theorems/f52bdc1b-371e-518b-b81d-45d7053e95e1
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb Der Dop   mul 56beeddd8301: P2 M Positivity Theory Rg Bc C Cxb Der Dop   mul 56beeddd8301
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb Der Dop   mul 56beeddd8301 construction uses the P2 M Positivity Theory Rg Bc C Cxb Der Dop   mul 56beeddd8301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L52-L67

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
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
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxbDer
open PositivityTheory.RgBcC
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_CxbDer_Dop___mul_56beeddd8301 (B : X n) (m : Md n → ℂ) (x : abelian₂ n) :
    Dop B (ExteriorAlgebra.ι ℂ m * x) = ExteriorAlgebra.ι ℂ (mv B m) * x + ExteriorAlgebra.ι ℂ m * Dop B x := by sorry

alias «PositivityTheory».«RgBcC».«CxbDer».«Dop_ι_mul» := P2M_PositivityTheory_RgBcC_CxbDer_Dop___mul_56beeddd8301
