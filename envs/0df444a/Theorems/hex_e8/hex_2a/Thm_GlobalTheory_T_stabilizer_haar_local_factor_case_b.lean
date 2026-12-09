-- Prove2me | Theorems.hex_e8.hex_2a.Thm_GlobalTheory_T_stabilizer_haar_local_factor_case_b
-- name    : GlobalTheory.T.stabilizer_haar_local_factor_case_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:18:07.9611+00:00
-- url     : https://prove2.me/theorems/e82af4fc-cbca-58b5-b189-b88b52320049
-- title:
--   T: stabilizer haar local factor case b
-- statement:
--   The T construction uses the stabilizer haar local factor case b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseBStatement.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseBStatement.lean#L10-L19

import Mathlib
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseBStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_haar_local_factor_case_b : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))), μK.IsHaarMeasure → ∀ f : UA σ G.V'.J → ℂ,
      (∃ U ∈ 𝓝 (1 : UA σ G.V'.J), ∀ g ∈ UAt σ G.V' (evFin F v), ∀ x ∈ U, x ∈ UAt σ G.V' (evFin F v) → f (g * x) = f g) →
      (∀ u ∈ unip σ G.V' H, u ∈ UAt σ G.V' (evFin F v) → ∀ g ∈ UAt σ G.V' (evFin F v), f (u * g) = f g) →
      (∀ t g₀ m, IsLevi H t g₀ m → m ∈ UAt σ G.V' (evFin F v) → g₀ ∈ UAt σ G₁.V' (evFin F v) →
        ∀ g ∈ UAt σ G.V' (evFin F v), f (m * g) = ((absE F E t : ℝ) : ℂ) ^ (b + 1) * f g) →
      ∀ g ∈ UAt σ G.V' (evFin F v), ∫ k, f (k.1 * g) ∂μK = ∫ k, f k.1 ∂μK := by sorry
