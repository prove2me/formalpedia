-- Prove2me | Theorems.hex_f2.hex_a5.Thm_GlobalTheory_T_formalFibre_isRegularRing_essFiniteType_int
-- name    : GlobalTheory.T.formalFibre_isRegularRing_essFiniteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:55:05.44746+00:00
-- url     : https://prove2.me/theorems/f2a52324-2804-5569-a7f3-6703ae783ab3
-- title:
--   T: formal Fibre is Regular Ring ess Finite Type int
-- statement:
--   The T construction uses the formal Fibre is Regular Ring ess Finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeIntStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeIntStatement.lean#L6-L7

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
import Mathlib
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalFibre_isRegularRing_essFiniteType_int : ∀ (R K : Type) [CommRing R] [IsLocalRing R] [Algebra.EssFiniteType ℤ R] [Field K] [Algebra R K] [Algebra.EssFiniteType R K], IsRegularRing (AdicCompletion (maximalIdeal R) R ⊗[R] K) := by sorry
