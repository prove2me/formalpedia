-- Prove2me | Theorems.hex_e6.hex_b0.Thm_GlobalTheory_LocM_Cht_EmbExt_mem_idl
-- name    : GlobalTheory.LocM.Cht.EmbExt.mem_idl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:58:44.047973+00:00
-- url     : https://prove2.me/theorems/e6b0753c-af7a-5833-ac3b-e90e05266fbf
-- title:
--   Emb Ext: mem idl
-- statement:
--   The Emb Ext construction uses the mem idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L40-L42

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt

theorem GlobalTheory.LocM.Cht.EmbExt.mem_idl {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (x : 𝓞 F) :
    x ∈ idl F A ↔ A.valuation (algebraMap F Ω (x : F)) < 1 := by sorry
