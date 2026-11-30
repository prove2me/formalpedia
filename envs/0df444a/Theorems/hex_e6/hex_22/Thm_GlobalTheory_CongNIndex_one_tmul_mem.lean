-- Prove2me | Theorems.hex_e6.hex_22.Thm_GlobalTheory_CongNIndex_one_tmul_mem
-- name    : GlobalTheory.CongNIndex.one_tmul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:11.521577+00:00
-- url     : https://prove2.me/theorems/e6220024-eb3d-40bd-954f-843c9ef3e226
-- title:
--   Cong NIndex: one tmul mem
-- statement:
--   The Cong NIndex construction uses the one tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitsFiniteCosets.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitsFiniteCosets.lean#L21-L23

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CongNIndex.one_tmul_mem {a : FiniteAdeleRing (𝓞 F) F} (ha : a ∈ intAd F) :
    (1 : E) ⊗ₜ[F] a ∈ RInt F E := by sorry
