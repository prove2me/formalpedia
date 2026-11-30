-- Prove2me | Theorems.hex_f6.hex_da.Thm_P2M_PositivityTheory_RgBcC_Cxb_Pm___mul_a3cc3df1a31a
-- name    : P2M_PositivityTheory_RgBcC_Cxb_Pm___mul_a3cc3df1a31a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:31.447418+00:00
-- url     : https://prove2.me/theorems/f6da3637-a682-5a2a-af6f-453e4c6b494d
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb Pm   mul a3cc3df1a31a: P2 M Positivity Theory Rg Bc C Cxb Pm   mul a3cc3df1a31a
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb Pm   mul a3cc3df1a31a construction uses the P2 M Positivity Theory Rg Bc C Cxb Pm   mul a3cc3df1a31a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L47-L69

import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Definitions.hex_b8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ToLinSmulOne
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxb
open PositivityTheory.RgBcC
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_Cxb_Pm___mul_a3cc3df1a31a (s : ℂ) (v : Md n → ℂ) (y : abelian₂ n) :
    Pm n s (ιE n v * y) = ιE n v * ExteriorAlgebra.map (Matrix.toLin' (s • (1 : Matrix (Md n) (Md n) ℂ))) y +
      s • (ιE n v * Pm n s y) := by sorry

alias «PositivityTheory».«RgBcC».«Cxb».«Pm_ι_mul» := P2M_PositivityTheory_RgBcC_Cxb_Pm___mul_a3cc3df1a31a
