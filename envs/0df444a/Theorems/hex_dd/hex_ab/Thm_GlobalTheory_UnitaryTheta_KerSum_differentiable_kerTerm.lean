-- Prove2me | Theorems.hex_dd.hex_ab.Thm_GlobalTheory_UnitaryTheta_KerSum_differentiable_kerTerm
-- name    : GlobalTheory.UnitaryTheta.KerSum.differentiable_kerTerm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:41.131275+00:00
-- url     : https://prove2.me/theorems/ddabc239-765a-5b0c-8369-5200cce1ee43
-- title:
--   Ker Sum: differentiable ker Term
-- statement:
--   The Ker Sum construction uses the differentiable ker Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeisenbergReproducingKernelSumSpec.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeisenbergReproducingKernelSumSpec.lean#L43-L52

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_1f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableExpNegHermStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.KerSum

theorem GlobalTheory.UnitaryTheta.KerSum.differentiable_kerTerm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (H : Sesq V) (x z : V) :
    Differentiable ℂ (fun w => kerTerm H x w z) := by sorry
