-- Prove2me | Theorems.hex_e8.hex_9a.Thm_GlobalTheory_JSW_KerCusp_continuous_unip
-- name    : GlobalTheory.JSW.KerCusp.continuous_unip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:56.291468+00:00
-- url     : https://prove2.me/theorems/e89ae038-df88-575a-8c83-7886fbffb76c
-- title:
--   Ker Cusp: continuous unip
-- statement:
--   The Ker Cusp construction uses the continuous unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperator.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperator.lean#L12-L21

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperator
import Theorems.hex_1a.hex_38.Thm_GlobalTheory_CuspRep_JointCont_continuous_unip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KerCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.KerCusp.continuous_unip {r : ℕ} : Continuous (fun x : BlockIx a r → Ad E => (unip x : GA E a)) := by sorry
