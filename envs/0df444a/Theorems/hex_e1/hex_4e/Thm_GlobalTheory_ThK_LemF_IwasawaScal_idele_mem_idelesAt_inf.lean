-- Prove2me | Theorems.hex_e1.hex_4e.Thm_GlobalTheory_ThK_LemF_IwasawaScal_idele_mem_idelesAt_inf
-- name    : GlobalTheory.ThK.LemF.IwasawaScal.idele_mem_idelesAt_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:47.027262+00:00
-- url     : https://prove2.me/theorems/e14e8eeb-3052-56aa-8604-34b4aac10ac1
-- title:
--   Iwasawa Scal: idele mem ideles At inf
-- statement:
--   The Iwasawa Scal construction uses the idele mem ideles At inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanEigenvectorIdeleMem.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanEigenvectorIdeleMem.lean#L10-L34

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanEigenvectorIdeleMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.IwasawaScal

theorem GlobalTheory.ThK.LemF.IwasawaScal.idele_mem_idelesAt_inf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ : ℕ),
    H.IsAdapted σ B X X₁ i₀ i₁ → ∀ p ∈ UAt σ X (evI F), ∀ t : (AE F E)ˣ,
    mat p *ᵥ incV F H.x = t.1 • incV F H.x → t ∈ idelesAt E (evI F) := by sorry
