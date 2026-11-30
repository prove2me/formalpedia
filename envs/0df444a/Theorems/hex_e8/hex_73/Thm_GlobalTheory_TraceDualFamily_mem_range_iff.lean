-- Prove2me | Theorems.hex_e8.hex_73.Thm_GlobalTheory_TraceDualFamily_mem_range_iff
-- name    : GlobalTheory.TraceDualFamily.mem_range_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:08:59.3712+00:00
-- url     : https://prove2.me/theorems/e8733a49-a4fc-5d7f-9a27-d8b582786434
-- title:
--   Trace Dual Family: mem range iff
-- statement:
--   The Trace Dual Family construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTraceDualFamilyInverseHalfDifferent.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTraceDualFamilyInverseHalfDifferent.lean#L22-L23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory
open GlobalTheory.TraceDualFamily
open scoped nonZeroDivisors
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem GlobalTheory.TraceDualFamily.mem_range_iff (x : K) : x ∈ (algebraMap (𝓞 K) K).range ↔ IsIntegral ℤ x := by sorry
