-- Prove2me | Theorems.hex_fa.hex_45.Thm_GlobalTheory_ArchFinSplit_archPart_finIncl
-- name    : GlobalTheory.ArchFinSplit.archPart_finIncl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:11:13.682043+00:00
-- url     : https://prove2.me/theorems/fa450fe8-20f8-597b-9b0f-29fb321a725e
-- title:
--   Arch Fin Split: arch Part fin Incl
-- statement:
--   The Arch Fin Split construction uses the arch Part fin Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchPartFinIncl.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchPartFinIncl.lean#L36-L44

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchFinSplit
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ArchFinSplit.archPart_finIncl (τ : ∀ w : InfinitePlace F, EmbOver E w) (y : E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    archPart τ (finIncl F E y) = 0 := by sorry
