-- Prove2me | Theorems.hex_f0.hex_be.Thm_GlobalTheory_map_linearForm_mem_span_of_mem_span_map
-- name    : GlobalTheory.map_linearForm_mem_span_of_mem_span_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:57.53566+00:00
-- url     : https://prove2.me/theorems/f0bec29d-1039-5c0f-9549-b0b69f1d0530
-- title:
--   Global Theory: map linear Form mem span of mem span map
-- statement:
--   The Global Theory construction uses the map linear Form mem span of mem span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L32-L56

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormSpanRepNondegenerateMapRepIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {a : ℕ}

theorem GlobalTheory.map_linearForm_mem_span_of_mem_span_map (A : ι → Matrix (Fin a) (Fin a) K)
    {y : Matrix (Fin a) (Fin a) L}
    (hy : y ∈ Submodule.span L (Set.range fun g => (A g).map (algebraMap K L)))
    (φ : L →ₗ[K] K) : y.map φ ∈ Submodule.span K (Set.range A) := by sorry
