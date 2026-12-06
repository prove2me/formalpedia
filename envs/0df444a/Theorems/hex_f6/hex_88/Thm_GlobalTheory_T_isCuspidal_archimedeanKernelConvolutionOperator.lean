-- Prove2me | Theorems.hex_f6.hex_88.Thm_GlobalTheory_T_isCuspidal_archimedeanKernelConvolutionOperator
-- name    : GlobalTheory.T.isCuspidal_archimedeanKernelConvolutionOperator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:37.519627+00:00
-- url     : https://prove2.me/theorems/f688cd44-176f-5c82-bb7a-b872a19934da
-- title:
--   T: is Cuspidal archimedean Kernel Convolution Operator
-- statement:
--   The T construction uses the is Cuspidal archimedean Kernel Convolution Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperatorStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperatorStatement.lean#L6-L9

import Mathlib
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperator
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_8c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCuspidal_archimedeanKernelConvolutionOperator : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    [SFinite ν] (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a, IsBCC φ.1 →
      IsCuspidal (kerOp ν k γ φ.1) := by sorry
