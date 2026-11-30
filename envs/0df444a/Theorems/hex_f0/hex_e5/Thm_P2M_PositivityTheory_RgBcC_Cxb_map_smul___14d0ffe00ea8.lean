-- Prove2me | Theorems.hex_f0.hex_e5.Thm_P2M_PositivityTheory_RgBcC_Cxb_map_smul___14d0ffe00ea8
-- name    : P2M_PositivityTheory_RgBcC_Cxb_map_smul___14d0ffe00ea8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:10.424254+00:00
-- url     : https://prove2.me/theorems/f0e5a094-0f9d-5bd9-84e3-2de751740efc
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb map smul   14d0ffe00ea8: P2 M Positivity Theory Rg Bc C Cxb map smul   14d0ffe00ea8
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb map smul   14d0ffe00ea8 construction uses the P2 M Positivity Theory Rg Bc C Cxb map smul   14d0ffe00ea8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/ToLinSmulOne.lean#L21-L24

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

theorem P2M_PositivityTheory_RgBcC_Cxb_map_smul___14d0ffe00ea8 (s : ℂ) (v : Md n → ℂ) :
    ExteriorAlgebra.map (Matrix.toLin' (s • (1 : Matrix (Md n) (Md n) ℂ))) (ιE n v) = s • ιE n v := by sorry

alias «PositivityTheory».«RgBcC».«Cxb».«map_smul_ι» := P2M_PositivityTheory_RgBcC_Cxb_map_smul___14d0ffe00ea8
