-- Prove2me | Theorems.hex_e8.hex_52.Thm_GlobalTheory_HTIndex_index_mul_gram
-- name    : GlobalTheory.HTIndex.index_mul_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:31.026155+00:00
-- url     : https://prove2.me/theorems/e8520681-e1de-52c2-b321-93ce008c8512
-- title:
--   HTIndex: index mul gram
-- statement:
--   The HTIndex construction uses the index mul gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L126-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L126-L193

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {v : Valuation C ℝ≥0}

theorem GlobalTheory.HTIndex.index_mul_gram [FiniteDimensional C U] (hv : v.Integers O) {p q : ℕ} (B : U →ₗ[C] U →ₗ[C] C)
    {L S : Submodule O U} {W W' : Submodule C U} {u : Fin p → U} {u' z : Fin q → U} {I : Ideal O}
    (hI : HasIndex C (p + q) L (Submodule.span O (Set.range u) ⊔ Submodule.span O (Set.range u')) I)
    (hW : Module.finrank C W = p) (hW' : Module.finrank C W' = q) (hu : ∀ a, u a ∈ W) (hz : ∀ b, z b ∈ W')
    (hzS : ∀ b, z b ∈ S) (hS : ∀ y ∈ W', y ∈ S ↔ ∀ x ∈ L, ∃ c : O, algebraMap O C c = B x y)
    (horth : ∀ a b, B (u a) (z b) = 0) {G : Matrix (Fin q) (Fin q) O} (hG : G.det ≠ 0)
    (hGram : ∀ a b, B (u' a) (z b) = algebraMap O C (G a b)) :
    ∃ I₁ I₂ : Ideal O, HasIndex C p (L ⊓ W.restrictScalars O) (Submodule.span O (Set.range u)) I₁ ∧
      HasIndex C q (S ⊓ W'.restrictScalars O) (Submodule.span O (Set.range z)) I₂ ∧
      I₁ * Ideal.span {G.det} = I * I₂ := by sorry
