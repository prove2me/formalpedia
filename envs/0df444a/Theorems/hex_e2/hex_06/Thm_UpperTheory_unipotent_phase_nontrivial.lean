-- Prove2me | Theorems.hex_e2.hex_06.Thm_UpperTheory_unipotent_phase_nontrivial
-- name    : UpperTheory.unipotent_phase_nontrivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:22.720588+00:00
-- url     : https://prove2.me/theorems/e206f45f-a7e5-5c20-84a6-66c903f4c6d1
-- title:
--   Upper Theory: unipotent phase nontrivial
-- statement:
--   The Upper Theory construction uses the unipotent phase nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentPhaseNontrivial.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentPhaseNontrivial.lean#L81-L107

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_cc.hex_08.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsUnipotentHeisenberg
import Definitions.hex_8c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOneStatement
import Definitions.hex_6b.hex_0d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentPhaseNontrivial
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open UpperTheory.HermPhaseNe GlobalTheory.UnipMass

theorem UpperTheory.unipotent_phase_nontrivial :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ r s r₁ s₁ : ℕ),
        B.IsGood σ → X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ j₀ j₁ →
        ∀ ξ : Fin n₁ → E, ξ ≠ 0 → ∃ g ∈ unip σ X H, B.ψ (-GlobalTheory.IsoPhase.phase σ X H ξ g) ≠ 1 := by sorry
