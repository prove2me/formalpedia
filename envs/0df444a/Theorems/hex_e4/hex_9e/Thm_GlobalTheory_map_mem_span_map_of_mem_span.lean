-- Prove2me | Theorems.hex_e4.hex_9e.Thm_GlobalTheory_map_mem_span_map_of_mem_span
-- name    : GlobalTheory.map_mem_span_map_of_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:54.761226+00:00
-- url     : https://prove2.me/theorems/e49e6556-c1c3-5bad-b30e-5dfb4c6e0147
-- title:
--   Global Theory: map mem span map of mem span
-- statement:
--   The Global Theory construction uses the map mem span map of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormSpanRepNondegenerateMapRepIff.lean#L12-L30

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

theorem GlobalTheory.map_mem_span_map_of_mem_span (A : ι → Matrix (Fin a) (Fin a) K)
    {x : Matrix (Fin a) (Fin a) K} (hx : x ∈ Submodule.span K (Set.range A)) :
    x.map (algebraMap K L) ∈
      Submodule.span L (Set.range fun g => (A g).map (algebraMap K L)) := by sorry
