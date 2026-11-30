-- Prove2me | Theorems.hex_fe.hex_f9.Thm_GlobalTheory_PlaceConjQ_mem_Ine_smul_iff
-- name    : GlobalTheory.PlaceConjQ.mem_Ine_smul_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:58.93083+00:00
-- url     : https://prove2.me/theorems/fef96b37-bb19-51a3-9f82-ad98c5b9e6ec
-- title:
--   Place Conj Q: mem Ine smul iff
-- statement:
--   The Place Conj Q construction uses the mem Ine smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L25-L36

import Mathlib
import Definitions.hex_a2.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_HatTripleRepresentations_GradedDegreeZeroLocal
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Pointwise
open GlobalTheory GlobalTheory.PlaceConjQ

theorem GlobalTheory.PlaceConjQ.mem_Ine_smul_iff {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (x σ : Formalism.ConjugateSelfDual.G F Ω) :
    σ ∈ Formalism.MainNotions.V.Lang.Ine (F := F) (x • A) ↔ x⁻¹ * σ * x ∈ Formalism.MainNotions.V.Lang.Ine (F := F) A := by sorry
