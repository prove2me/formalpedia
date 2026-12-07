-- Prove2me | Theorems.hex_fd.hex_72.Thm_GlobalTheory_UnipConj_MulLaw_coA_coC_mul
-- name    : GlobalTheory.UnipConj.MulLaw.coA_coC_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:51.739569+00:00
-- url     : https://prove2.me/theorems/fd72f83e-f29f-5f79-a21d-9b19cc3551a0
-- title:
--   Mul Law: co A co C mul
-- statement:
--   The Mul Law construction uses the co A co C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L60-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L60-L177

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoACoCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipConj GlobalTheory.UnipConj.MulLaw
open Matrix GlobalTheory.ThK.UnipDom GlobalTheory.LeviElem GlobalTheory.ThK.UnipDom.Additive

theorem GlobalTheory.UnipConj.MulLaw.coA_coC_mul : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ n₁ ∈ unip σ G.V H, ∀ n₂ ∈ unip σ G.V H,
    GlobalTheory.ThK.UnipDom.coA σ G.V.J H (n₁ * n₂) = GlobalTheory.ThK.UnipDom.coA σ G.V.J H n₁ + GlobalTheory.ThK.UnipDom.coA σ G.V.J H n₂ ∧
    GlobalTheory.ThK.UnipDom.coC σ G.V.J H (n₁ * n₂) = GlobalTheory.ThK.UnipDom.coC σ G.V.J H n₁ + GlobalTheory.ThK.UnipDom.coC σ G.V.J H n₂ +
      GlobalTheory.ThK.UnipDom.coA σ G.V.J H n₁ ⬝ᵥ GlobalTheory.UnipConj.betaOf σ G₁.V.J (GlobalTheory.ThK.UnipDom.coA σ G.V.J H n₂) := by sorry
